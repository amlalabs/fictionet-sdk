import LinkLayer.Lemmas.Receive.View
import LinkLayer.Lemmas.StationSend

/-! # Link layer receive: Ethernet framing, `ndwire.envelope`, and `ndwire.read`

This file: `mbyte_props`, `feed_total_le`, `feed_exact_drive`, `run_header_total`, `run_option_total`, `run_loop_total`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerReceive

local notation "wire " p => List.map _root_.Link.ofWire (Slice.val p)

/-- Every non-full `mbyte` step increases `total` by at most 1, preserves `receiver`,
only sets `done = true` together with `out = some (.Err _)`, and only produces
`.More` (never `.Last`) in `out`. -/
theorem mbyte_props {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s t : fictionet_proto_link.ndp.Message R) (b : U8)
    (h : LinkNdRun.mbyte inst s b = ok t) :
    t.total.val ≤ s.total.val + 1 ∧
    t.receiver = s.receiver ∧
    (LinkNdRun.Full s → t = s) ∧
    (s.done = false → s.out = none →
      ((t.done = false ∧ (t.out = none ∨ ∃ ev, t.out = some (.Ok (.More ev)))) ∨
       (t.done = true ∧ ∃ e, t.out = some (.Err e))) ∧ t.ended = s.ended) := by
  by_cases hf : LinkNdRun.Full s
  · rw [LinkNdRun.byte_full inst s b hf] at h
    have heq := (ok_inj h).symm; subst heq
    refine ⟨by omega, rfl, fun _ => rfl, fun hd ho => ?_⟩
    exact ⟨Or.inl ⟨hd, Or.inl ho⟩, rfl⟩
  · have hnf : s.done = false := by
      cases h1 : s.done
      · rfl
      · exact absurd (Or.inl h1) hf
    have hout : s.out = none := by
      cases h1 : s.out
      · rfl
      · exact absurd (Or.inr (by simp [h1])) hf
    unfold LinkNdRun.mbyte fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.byte at h
    rw [LinkNdRun.full_spec] at h
    simp only [hnf, hout, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Std.bind_ok] at h
    obtain ⟨⟨res, s1⟩, hadv, hres⟩ := bind_eq_ok_iff h
    -- Properties of `option_kind`, `option_length`, `option_body`, `finish_option`, `option_byte`, `header_byte`
    have h_okind : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.option_kind inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.out = u.out ∧ u'.ended = u.ended := by
      intro u r u' ho
      unfold fictionet_proto_link.ndp.Message.option_kind at ho
      obtain ⟨f, _, ho⟩ := bind_eq_ok_iff ho
      dsimp only [lift] at ho; rw [Std.bind_ok] at ho
      obtain ⟨r0, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Continue val =>
        obtain ⟨r1, _, ho⟩ := bind_eq_ok_iff ho
        obtain ⟨cf1, _, ho⟩ := bind_eq_ok_iff ho
        cases cf1 with
        | Continue val1 => obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | Break _ =>
          obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h_olen : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.option_length inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.out = u.out ∧ u'.ended = u.ended := by
      intro u r u' ho
      unfold fictionet_proto_link.ndp.Message.option_length at ho
      obtain ⟨r0, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Continue val =>
        obtain ⟨r1, _, ho⟩ := bind_eq_ok_iff ho
        obtain ⟨cf1, _, ho⟩ := bind_eq_ok_iff ho
        cases cf1 with
        | Continue val1 =>
          obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | Break _ =>
          obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h_obody : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.option_body inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.out = u.out ∧ u'.ended = u.ended := by
      intro u r u' ho
      unfold fictionet_proto_link.ndp.Message.option_body at ho
      obtain ⟨⟨r0, f⟩, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Continue val => cases val <;> (obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h_fin : ∀ (u : fictionet_proto_link.ndp.Message R) opt r u',
        fictionet_proto_link.ndp.Message.finish_option inst u opt = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.ended = u.ended ∧
        (u'.out = u.out ∨ ∃ ev, u'.out = some (.Ok (.More ev))) := by
      intro u opt r u' ho
      unfold fictionet_proto_link.ndp.Message.finish_option at ho
      obtain ⟨r0, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Continue val =>
        rcases val with ⟨opt1, del⟩
        cases del with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ho
          obtain ⟨-, rfl⟩ := ok_prod_inj ho
          exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
        | true =>
          simp only [↓reduceIte] at ho
          obtain ⟨-, rfl⟩ := ok_prod_inj ho
          exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨_, rfl⟩⟩
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    have h_ob : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.option_byte inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.ended = u.ended ∧
        (u'.out = u.out ∨ ∃ ev, u'.out = some (.Ok (.More ev))) := by
      intro u r u' ho
      have h_after : ∀ (u1 : fictionet_proto_link.ndp.Message R) (r0 : core.result.Result Unit fictionet_proto_link.ndp.Error),
          u1.total = u.total → u1.receiver = u.receiver → u1.done = u.done → u1.out = u.out → u1.ended = u.ended →
          (do
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
            match cf with
            | .Continue _ =>
              let o ← lift (Usize.checked_add u1.option_have 1#usize)
              let r1 ← core.option.Option.ok_or o fictionet_proto_link.ndp.Error.Length
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | .Continue val =>
                if (val >= 2#usize) && (val = u1.option_size) then
                  let (r2, u2) ← fictionet_proto_link.ndp.Message.finish_option inst
                    { u1 with option_have := val } u1.option
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | .Continue _ => ok (core.result.Result.Ok (), u2)
                  | .Break residual =>
                    let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
                    ok (r3, u2)
                else ok (core.result.Result.Ok (), { u1 with option_have := val })
              | .Break residual =>
                let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
                ok (r2, u1)
            | .Break residual =>
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
              ok (r1, u1)) = ok (r, u') →
          u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.ended = u.ended ∧
          (u'.out = u.out ∨ ∃ ev, u'.out = some (.Ok (.More ev))) := by
        intro u1 r0 ht hr hd hout1 hend1 hm
        obtain ⟨cf, _, hm⟩ := bind_eq_ok_iff hm
        cases cf with
        | Break _ =>
          obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht, hr, hd, hend1, Or.inl hout1⟩
        | Continue _ =>
          dsimp only [lift] at hm; rw [Std.bind_ok] at hm
          obtain ⟨r1, _, hm⟩ := bind_eq_ok_iff hm
          obtain ⟨cf1, _, hm⟩ := bind_eq_ok_iff hm
          cases cf1 with
          | Break _ =>
            obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht, hr, hd, hend1, Or.inl hout1⟩
          | Continue val =>
            by_cases hcond : ((val >= 2#usize) && (val = u1.option_size)) = true
            · simp only [hcond, ↓reduceIte] at hm
              obtain ⟨⟨r2, u2⟩, hfin, hm⟩ := bind_eq_ok_iff hm
              obtain ⟨ht2, hr2, hd2, hend2, ho2⟩ := h_fin _ _ _ _ hfin
              obtain ⟨cf2, _, hm⟩ := bind_eq_ok_iff hm
              cases cf2 with
              | Continue _ =>
                obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht2.trans ht, hr2.trans hr, hd2.trans hd,
                  hend2.trans hend1, ho2.imp (fun e => e.trans hout1) id⟩
              | Break _ =>
                obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm
                obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht2.trans ht, hr2.trans hr, hd2.trans hd,
                  hend2.trans hend1, ho2.imp (fun e => e.trans hout1) id⟩
            · simp only [hcond, ↓reduceIte] at hm
              obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ⟨ht, hr, hd, hend1, Or.inl hout1⟩
      unfold fictionet_proto_link.ndp.Message.option_byte at ho
      cases hhv : u.option_have.val with
      | zero =>
        simp only [hhv] at ho
        obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
        obtain ⟨ht, hr, hd, hout1, hend1⟩ := h_okind u r0 u1 h1
        exact h_after u1 r0 ht hr hd hout1 hend1 ho
      | succ k =>
        cases k with
        | zero =>
          simp only [hhv] at ho
          obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
          obtain ⟨ht, hr, hd, hout1, hend1⟩ := h_olen u r0 u1 h1
          exact h_after u1 r0 ht hr hd hout1 hend1 ho
        | succ m =>
          simp only [hhv] at ho
          obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
          obtain ⟨ht, hr, hd, hout1, hend1⟩ := h_obody u r0 u1 h1
          exact h_after u1 r0 ht hr hd hout1 hend1 ho
    have h_hb : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
        fictionet_proto_link.ndp.Message.header_byte inst u b = ok (r, u') →
        u'.total = u.total ∧ u'.receiver = u.receiver ∧ u'.done = u.done ∧ u'.ended = u.ended ∧
        (u'.out = u.out ∨ ∃ ev, u'.out = some (.Ok (.More ev))) := by
      intro u r u' ho
      unfold fictionet_proto_link.ndp.Message.header_byte at ho
      obtain ⟨⟨r0, f⟩, _, ho⟩ := bind_eq_ok_iff ho
      obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
      cases cf with
      | Break _ =>
        obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      | Continue val =>
        cases val with
        | none => obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
        | some hdr =>
          obtain ⟨⟨r1, u1⟩, hacc, ho⟩ := bind_eq_ok_iff ho
          have h_acc : u1.total = u.total ∧ u1.receiver = u.receiver ∧ u1.done = u.done ∧ u1.ended = u.ended ∧
              (u1.out = u.out ∨ ∃ ev, u1.out = some (.Ok (.More ev))) := by
            unfold fictionet_proto_link.ndp.Message.accept_header at hacc
            obtain ⟨r2, _, hacc⟩ := bind_eq_ok_iff hacc
            obtain ⟨cf2, _, hacc⟩ := bind_eq_ok_iff hacc
            cases cf2 with
            | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj hacc; exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨_, rfl⟩⟩
            | Break _ =>
              obtain ⟨_, _, hacc⟩ := bind_eq_ok_iff hacc; obtain ⟨-, rfl⟩ := ok_prod_inj hacc; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
          obtain ⟨cf1, _, ho⟩ := bind_eq_ok_iff ho
          cases cf1 with
          | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact h_acc
          | Break _ =>
            obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact h_acc
    have hadv_props : s1.total.val ≤ s.total.val + 1 ∧ s1.receiver = s.receiver ∧
        s1.done = false ∧ s1.ended = s.ended ∧ (s1.out = none ∨ ∃ ev, s1.out = some (.Ok (.More ev))) := by
      unfold fictionet_proto_link.ndp.Message.advance_byte at hadv
      obtain ⟨i, _, hadv⟩ := bind_eq_ok_iff hadv
      split at hadv
      · obtain ⟨-, rfl⟩ := ok_prod_inj hadv; exact ⟨by omega, rfl, hnf, rfl, Or.inl hout⟩
      · dsimp only [lift] at hadv; rw [Std.bind_ok] at hadv
        obtain ⟨r0, hr0, hadv⟩ := bind_eq_ok_iff hadv
        obtain ⟨cf, hcf, hadv⟩ := bind_eq_ok_iff hadv
        cases cf with
        | Break _ =>
          obtain ⟨_, _, hadv⟩ := bind_eq_ok_iff hadv
          obtain ⟨-, rfl⟩ := ok_prod_inj hadv; exact ⟨by omega, rfl, hnf, rfl, Or.inl hout⟩
        | Continue val =>
          have hval : val.val = s.total.val + 1 := by
            cases hca : Usize.checked_add s.total 1#usize with
            | none =>
              simp [hca, core.option.Option.ok_or] at hr0
              rw [← hr0] at hcf; simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            | some v =>
              have hc := Usize.checked_add_bv_spec s.total 1#usize
              rw [hca] at hc hr0
              simp [core.option.Option.ok_or] at hr0
              rw [← hr0] at hcf; simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
              subst hcf; simp at hc; exact hc.2.1
          obtain ⟨p0, _, hadv⟩ := bind_eq_ok_iff hadv
          obtain ⟨⟨_, i1, _⟩, _, hadv⟩ := bind_eq_ok_iff hadv
          split at hadv
          · obtain ⟨ht, hr, hd, hend, ho⟩ := h_ob _ _ _ hadv
            exact ⟨by rw [ht, hval], hr, hd.trans hnf, hend, ho.imp (fun e => e.trans hout) id⟩
          · obtain ⟨ht, hr, hd, hend, ho⟩ := h_hb _ _ _ hadv
            exact ⟨by rw [ht, hval], hr, hd.trans hnf, hend, ho.imp (fun e => e.trans hout) id⟩
    cases res with
    | Ok _ =>
      have ht := ok_inj hres; subst ht
      exact ⟨hadv_props.1, hadv_props.2.1, fun h => absurd h hf,
        fun _ _ => ⟨Or.inl ⟨hadv_props.2.2.1, hadv_props.2.2.2.2⟩, hadv_props.2.2.2.1⟩⟩
    | Err e =>
      have ht := ok_inj hres; subst ht
      exact ⟨hadv_props.1, hadv_props.2.1, fun h => absurd h hf,
        fun _ _ => ⟨Or.inr ⟨rfl, e, rfl⟩, hadv_props.2.2.2.1⟩⟩

theorem feed_total_le {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (l : List U8) : ∀ (s t : fictionet_proto_link.ndp.Message R),
    LinkNdRun.feed inst s l = ok t → t.total.val ≤ s.total.val + l.length := by
  induction l with
  | nil =>
    intro s t h; simp only [LinkNdRun.feed, ok.injEq] at h; subst h; omega
  | cons b l ih =>
    intro s t h
    rw [LinkNdRun.feed_cons] at h
    obtain ⟨m, hm, hrest⟩ := bind_eq_ok_iff h
    have h1 := (mbyte_props inst s m b hm).1
    have h2 := ih m t hrest
    simp only [List.length_cons]; omega

/-- If `feed` consumes `l` and advances `total` by exactly `l.length`, every strict
prefix was not full, so `l.foldl (LinkNdDrive.step inst)` agrees with `feed`. -/
theorem feed_exact_drive {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (l : List U8) : ∀ (evs : List fictionet_proto_link.ndp.Event) (s t : fictionet_proto_link.ndp.Message R),
    LinkNdRun.feed inst s l = ok t → s.done = false → s.out = none →
    t.total.val = s.total.val + l.length →
    l.foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) =
      match t.out with
      | none => ok (.ok (evs, t))
      | some (.Ok (.More ev)) => ok (.ok (evs ++ [ev], { t with out := none }))
      | some (.Ok (.Last ev)) => ok (.ok (evs ++ [ev], { t with out := none }))
      | some (.Err e) => ok (.error e) := by
  induction l with
  | nil =>
    intro evs s t h _ ho _
    simp only [LinkNdRun.feed, ok.injEq] at h; subst h
    simp [ho]
  | cons b l ih =>
    intro evs s t h hsd hso htot
    rw [LinkNdRun.feed_cons] at h
    obtain ⟨m, hm, hrest⟩ := bind_eq_ok_iff h
    have hp := mbyte_props inst s m b hm
    have hle_rest := feed_total_le inst l m t hrest
    simp only [List.length_cons] at htot
    have hm_tot : m.total.val = s.total.val + 1 := by omega
    have hrest_tot : t.total.val = m.total.val + l.length := by omega
    cases l with
    | nil =>
      simp only [LinkNdRun.feed, ok.injEq] at hrest; subst hrest
      simp only [List.foldl_cons, List.foldl_nil]
      rcases hp.2.2.2 hsd hso with ⟨hmd, hmo | ⟨ev, hmo⟩⟩ | ⟨hmd, e, hmo⟩
      · rw [LinkNdDrive.step_quiet inst evs s m b hm hmd hmo]
        simp [hmo]
      · rw [LinkNdDrive.step_more inst evs s m b ev hm hmo]
        simp [hmo]
      · rw [LinkNdDrive.step_refuse inst evs s m b e hm hmo]
        simp [hmo]
    | cons b2 l2 =>
      -- `m` cannot be full, otherwise `feed_full` would freeze `total`
      have hmnf : ¬ LinkNdRun.Full m := by
        intro hfm
        rw [LinkNdRun.feed_full inst m (b2 :: l2) hfm] at hrest
        have heq := (ok_inj hrest).symm; subst heq
        simp only [List.length_cons] at hrest_tot; omega
      have hmd : m.done = false := by
        cases h1 : m.done
        · rfl
        · exact absurd (Or.inl h1) hmnf
      have hmo : m.out = none := by
        cases h1 : m.out
        · rfl
        · exact absurd (Or.inr (by simp [h1])) hmnf
      simp only [List.foldl_cons, LinkNdDrive.step_quiet inst evs s m b hm hmd hmo]
      exact ih evs m t hrest hmd hmo hrest_tot

/-- `run_header` advances `total` by `n.val` whenever it returns `some n`. -/
theorem run_header_total {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s u : fictionet_proto_link.ndp.Message R) (bytes : Slice U8) (n : Usize)
    (h : fictionet_proto_link.ndp.Message.run_header inst s bytes = ok (some n, u)) :
    u.total.val = s.total.val + n.val ∧ u.done = s.done ∧ u.receiver = s.receiver := by
  unfold fictionet_proto_link.ndp.Message.run_header at h
  obtain ⟨o, _, h⟩ := bind_eq_ok_iff h
  cases o with
  | none => exact absurd (ok_prod_inj h).1 (by simp)
  | some p =>
    rcases p with ⟨r, size⟩
    cases r with
    | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
    | Ok o1 =>
      cases o1 with
      | none => exact absurd (ok_prod_inj h).1 (by simp)
      | some hdr =>
        obtain ⟨r1, _, h⟩ := bind_eq_ok_iff h
        cases r1 with
        | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
        | Ok _ =>
          dsimp only [lift] at h; rw [Std.bind_ok] at h
          cases hca : Usize.checked_add s.total size with
          | none => simp only [hca] at h; exact absurd (ok_prod_inj h).1 (by simp)
          | some total =>
            simp only [hca, Std.bind_ok] at h
            obtain ⟨im, _, h⟩ := bind_eq_ok_iff h
            split at h
            · exact absurd (ok_prod_inj h).1 (by simp)
            · obtain ⟨o3, _, h⟩ := bind_eq_ok_iff h
              cases o3 with
              | none => exact absurd (ok_prod_inj h).1 (by simp)
              | some whole =>
                obtain ⟨⟨_, i1⟩, _, h⟩ := bind_eq_ok_iff h
                obtain ⟨hsn, rfl⟩ := ok_prod_inj h
                have hsz : size = n := Option.some.inj hsn
                subst hsz
                have hc := Usize.checked_add_bv_spec s.total size
                rw [hca] at hc
                exact ⟨hc.2.1, rfl, rfl⟩

/-- `run_option` advances `total` by `n.val` whenever it returns `some n`. -/
theorem run_option_total {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s u : fictionet_proto_link.ndp.Message R) (bytes : Slice U8) (n : Usize)
    (h : fictionet_proto_link.ndp.Message.run_option inst s bytes = ok (some n, u)) :
    u.total.val = s.total.val + n.val ∧ u.done = s.done ∧ u.receiver = s.receiver := by
  unfold fictionet_proto_link.ndp.Message.run_option at h
  dsimp only at h
  split at h
  · exact absurd (ok_prod_inj h).1 (by simp)
  · obtain ⟨_, _, h⟩ := bind_eq_ok_iff h
    obtain ⟨_, _, h⟩ := bind_eq_ok_iff h
    obtain ⟨r, _, h⟩ := bind_eq_ok_iff h
    cases r with
    | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
    | Ok _ =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok_iff h
      cases r1 with
      | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
      | Ok p =>
        rcases p with ⟨opt, size⟩
        change (if size < 8#usize then _ else _) = _ at h
        by_cases hsz : size < 8#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hsz)] at h
          exact absurd (ok_prod_inj h).1 (by simp)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hsz)] at h
          simp only [lift] at h
          cases hca : Usize.checked_add s.total size with
          | none => simp [hca] at h
          | some total =>
            simp only [hca, Std.bind_ok] at h
            obtain ⟨im, _, h⟩ := bind_eq_ok_iff h
            split at h
            · exact absurd (ok_prod_inj h).1 (by simp)
            · obtain ⟨o3, _, h⟩ := bind_eq_ok_iff h
              cases o3 with
              | none => exact absurd (ok_prod_inj h).1 (by simp)
              | some whole =>
                obtain ⟨o4, _, h⟩ := bind_eq_ok_iff h
                cases o4 with
                | none => exact absurd (ok_prod_inj h).1 (by simp)
                | some body =>
                  obtain ⟨fl, _, h⟩ := bind_eq_ok_iff h
                  obtain ⟨o5, _, h⟩ := bind_eq_ok_iff h
                  cases o5 with
                  | none => exact absurd (ok_prod_inj h).1 (by simp)
                  | some fields =>
                    obtain ⟨o6, _, h⟩ := bind_eq_ok_iff h
                    cases o6 with
                    | none => exact absurd (ok_prod_inj h).1 (by simp)
                    | some r2 =>
                      cases r2 with
                      | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
                      | Ok opt1 =>
                        obtain ⟨r3, _, h⟩ := bind_eq_ok_iff h
                        cases r3 with
                        | Err _ => exact absurd (ok_prod_inj h).1 (by simp)
                        | Ok p2 =>
                          rcases p2 with ⟨opt2, del⟩
                          obtain ⟨⟨_, i1⟩, _, h⟩ := bind_eq_ok_iff h
                          cases del with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at h
                            obtain ⟨hsn, rfl⟩ := ok_prod_inj h
                            have hsz : size = n := Option.some.inj hsn; subst hsz
                            have hc := Usize.checked_add_bv_spec s.total size
                            rw [hca] at hc; exact ⟨hc.2.1, rfl, rfl⟩
                          | true =>
                            simp only [↓reduceIte] at h
                            obtain ⟨hsn, rfl⟩ := ok_prod_inj h
                            have hsz : size = n := Option.some.inj hsn; subst hsz
                            have hc := Usize.checked_add_bv_spec s.total size
                            rw [hca] at hc; exact ⟨hc.2.1, rfl, rfl⟩

/-- What `run_loop_total` gives about `n`, `t`. -/
structure RunLoopTotalPost (R : Type) (inst : fictionet_proto_link.ndp.ReceiverView R) (bytes : Slice U8) (u : fictionet_proto_link.ndp.Message R) (taken : Usize) (n : Aeneas.Std.Usize) (t : fictionet_proto_link.ndp.Message R) : Prop where
  run : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst u bytes taken =
      ok (n, t)
  ge : taken.val ≤ n.val
  le : n.val ≤ bytes.val.length
  feed : LinkNdRun.feed inst u ((bytes.val.drop taken.val).take (n.val - taken.val)) = ok t
  total_eq : t.total.val = u.total.val + (n.val - taken.val)
  receiver_eq : t.receiver = u.receiver

/-- `run_loop` advances `total` by `n.val - taken.val`. -/
theorem run_loop_total {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (rx : _root_.Link.Nd.Receiver) (bytes : Slice U8) :
    ∀ (m : Nat) (u : fictionet_proto_link.ndp.Message R) (taken : Usize),
      bytes.val.length - taken.val = m → taken.val ≤ bytes.val.length →
      (∀ v, u.receiver = some v → LinkNdHeader.ReceiverCalls inst v rx) →
      LinkNdRun.Answers inst u.receiver →
      ∃ n t, RunLoopTotalPost R inst bytes u taken n t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro u taken hm hle hrx hans
  cases hfull : (u.done || u.out.isSome)
  swap
  · refine ⟨taken, u,
        { run := ?_, ge := le_refl _, le := hle, feed := by simp [LinkNdRun.feed],
          total_eq := by omega, receiver_eq := rfl }⟩
    rw [fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop,
      LinkNdRun.full_spec]
    simp [hfull]
  have hnf : u.done = false := by simp at hfull; exact hfull.1
  have hout : u.out = none := by
    simp at hfull; cases h : u.out with | none => rfl | some _ => simp [h] at hfull
  have hrest : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
      { start := taken } = ok (some (bytes.drop taken)) := by
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get,
      show taken ≤ bytes.length by scalar_tac]
  have hdrop : (bytes.drop taken).val = bytes.val.drop taken.val := by simp [Slice.drop]
  have step_cont : ∀ (size : Usize) (u' : fictionet_proto_link.ndp.Message R),
      0 < size.val → size.val ≤ (bytes.drop taken).val.length →
      LinkNdRun.feed inst u ((bytes.drop taken).val.take size.val) = ok u' →
      u'.total.val = u.total.val + size.val → u'.receiver = u.receiver →
      (∀ (t1 n : Usize) (t : fictionet_proto_link.ndp.Message R), taken + size = ok t1 →
        fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst u' bytes t1 =
          ok (n, t) →
        fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop inst u bytes taken =
          ok (n, t)) →
      ∃ n t, RunLoopTotalPost R inst bytes u taken n t := by
    intro size u' hpos hlen hf htot hr hstep
    rw [hdrop] at hlen hf
    simp only [List.length_drop] at hlen
    obtain ⟨t1, ht1, ht1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := taken) (y := size) (by have := bytes.property; scalar_tac))
    obtain ⟨n, t, ih_post⟩ :=
      ih (bytes.val.length - t1.val) (by omega) u' t1 rfl (by omega) (hr ▸ hrx) (hr ▸ hans)
    have hn1 := ih_post.ge
    have htn := ih_post.total_eq
    refine ⟨n, t,
        { run := hstep t1 n t ht1 ih_post.run, ge := by omega, le := ih_post.le, feed := ?_,
          total_eq := by omega, receiver_eq := ih_post.receiver_eq.trans hr }⟩
    have hsplit : (bytes.val.drop taken.val).take (n.val - taken.val) =
        (bytes.val.drop taken.val).take size.val ++
        (bytes.val.drop t1.val).take (n.val - t1.val) := by
      have : n.val - taken.val = size.val + (n.val - t1.val) := by omega
      rw [this, List.take_add, List.drop_drop, ht1v]
    rw [hsplit, LinkNdRun.feed_append, hf, bind_ok, ih_post.feed]
  by_cases hhd : u.header_done
  · by_cases hhave : u.option_have = 0#usize
    · obtain ⟨o, u', hro, hnone, hsome⟩ :=
        LinkNdRun.run_option_spec inst u (bytes.drop taken) hans hnf hout hhd hhave
      cases o with
      | none =>
        have hu := hnone rfl; subst hu
        refine ⟨taken, u',
            { run := ?_, ge := le_refl _, le := hle, feed := by simp [LinkNdRun.feed],
              total_eq := by omega, receiver_eq := rfl }⟩
        rw [fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop,
          LinkNdRun.full_spec]
        simp [hfull, hrest, hhd, hhave, hro]
      | some size =>
        obtain ⟨hpos, hlen, hf, ⟨-, hr, -⟩⟩ := hsome size rfl
        have htot := (run_option_total inst u u' (bytes.drop taken) size hro).1
        refine step_cont size u' hpos hlen hf htot hr (fun t1 n t ht1 hrun => ?_)
        rw [fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop,
          LinkNdRun.full_spec]
        simp [hfull, hrest, hhd, hhave, hro, ht1, hrun]
    · refine ⟨taken, u,
          { run := ?_, ge := le_refl _, le := hle, feed := by simp [LinkNdRun.feed],
            total_eq := by omega, receiver_eq := rfl }⟩
      rw [fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop,
        LinkNdRun.full_spec]
      simp [hfull, hrest, hhd, hhave]
  · have hhd' : u.header_done = false := by simpa using hhd
    cases hfix : u.fixed with
    | Start =>
      obtain ⟨o, u', hro, hnone, hsome⟩ :=
        LinkNdRun.run_header_spec inst rx u (bytes.drop taken) hrx hnf hout hhd' hfix
      cases o with
      | none =>
        have hu := hnone rfl; subst hu
        refine ⟨taken, u',
            { run := ?_, ge := le_refl _, le := hle, feed := by simp [LinkNdRun.feed],
              total_eq := by omega, receiver_eq := rfl }⟩
        rw [fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop,
          LinkNdRun.full_spec]
        simp [hfull, hrest, hhd', hfix, hro, fictionet_proto_link.ndp.fixed.Fixed.is_start]
      | some size =>
        obtain ⟨hpos, hlen, hf, -, hr⟩ := hsome size rfl
        have htot := (run_header_total inst u u' (bytes.drop taken) size hro).1
        refine step_cont size u' hpos hlen hf htot hr (fun t1 n t ht1 hrun => ?_)
        rw [fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop,
          LinkNdRun.full_spec]
        simp [hfull, hrest, hhd', hfix, hro, ht1, hrun,
          fictionet_proto_link.ndp.fixed.Fixed.is_start]
    | Body _ _ =>
      refine ⟨taken, u,
          { run := ?_, ge := le_refl _, le := hle, feed := by simp [LinkNdRun.feed],
            total_eq := by omega, receiver_eq := rfl }⟩
      rw [fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.run_loop,
        LinkNdRun.full_spec]
      simp [hfull, hrest, hhd', hfix, fictionet_proto_link.ndp.fixed.Fixed.is_start]

/-- If `mbyte inst s b = ok t` with `s.done = false`, `s.out = none`, and `s.total.val < LinkNdRun.MAX`,
then `t.total.val = s.total.val + 1`. -/
theorem mbyte_total_eq {R : Type} (inst : fictionet_proto_link.ndp.ReceiverView R)
    (s t : fictionet_proto_link.ndp.Message R) (b : U8)
    (h : LinkNdRun.mbyte inst s b = ok t)
    (hsd : s.done = false) (hso : s.out = none) (hlt : s.total.val < LinkNdRun.MAX) :
    t.total.val = s.total.val + 1 := by
  have h1 := mbyte_props inst s t b h
  unfold LinkNdRun.mbyte fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise.byte at h
  rw [LinkNdRun.full_spec] at h
  simp only [hsd, hso, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Std.bind_ok] at h
  obtain ⟨⟨res, s1⟩, hadv, hres⟩ := bind_eq_ok_iff h
  have ht_eq : t.total = s1.total := by cases res <;> (have ht := ok_inj hres; subst ht; rfl)
  rw [ht_eq]
  unfold fictionet_proto_link.ndp.Message.advance_byte at hadv
  rw [LinkNdRun.max_message, Std.bind_ok] at hadv
  have hnotge : ¬ (s.total ≥ UScalar.cast .Usize core.num.U32.MAX) := by
    intro hge
    have hmv := LinkNdRun.max_message_val
    have : (UScalar.cast .Usize core.num.U32.MAX : Usize).val ≤ s.total.val := by scalar_tac
    omega
  simp only [hnotge, ↓reduceIte] at hadv
  dsimp only [lift] at hadv; rw [Std.bind_ok] at hadv
  have hca_ok : ∃ v, Usize.checked_add s.total 1#usize = some v ∧ v.val = s.total.val + 1 := by
    have hc := Usize.checked_add_bv_spec s.total 1#usize
    cases hca : Usize.checked_add s.total 1#usize with
    | none =>
      rw [hca] at hc; simp at hc
      have hmax_lt : LinkNdRun.MAX ≤ Usize.max := by
        unfold LinkNdRun.MAX
        cases System.Platform.numBits_eq <;> simp [Usize.max, Usize.rMax, Usize.numBits,
          UScalar.max, UScalar.size, UScalarTy.numBits, *]
      omega
    | some v =>
      rw [hca] at hc; exact ⟨v, rfl, by simp at hc; exact hc.2.1⟩
  obtain ⟨val, hca, hval⟩ := hca_ok
  rw [hca] at hadv
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hadv
  obtain ⟨p0, _, hadv⟩ := bind_eq_ok_iff hadv
  obtain ⟨⟨_, i1, _⟩, _, hadv⟩ := bind_eq_ok_iff hadv
  -- Neither `option_byte` nor `header_byte` modifies `total`!
  have h_ob_tot : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
      fictionet_proto_link.ndp.Message.option_byte inst u b = ok (r, u') → u'.total = u.total := by
    intro u r u' ho
    -- Re-use the same observation: every branch in `option_byte` preserves `total`
    have h_okind : ∀ (x : fictionet_proto_link.ndp.Message R) r1 x1,
        fictionet_proto_link.ndp.Message.option_kind inst x b = ok (r1, x1) → x1.total = x.total := by
      intro x r1 x1 hk
      unfold fictionet_proto_link.ndp.Message.option_kind at hk
      obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; dsimp only [lift] at hk; rw [Std.bind_ok] at hk
      obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf, _, hk⟩ := bind_eq_ok_iff hk
      cases cf with
      | Continue _ =>
        obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf1, _, hk⟩ := bind_eq_ok_iff hk
        cases cf1 with
        | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
        | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
      | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
    have h_olen : ∀ (x : fictionet_proto_link.ndp.Message R) r1 x1,
        fictionet_proto_link.ndp.Message.option_length inst x b = ok (r1, x1) → x1.total = x.total := by
      intro x r1 x1 hk
      unfold fictionet_proto_link.ndp.Message.option_length at hk
      obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf, _, hk⟩ := bind_eq_ok_iff hk
      cases cf with
      | Continue _ =>
        obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf1, _, hk⟩ := bind_eq_ok_iff hk
        cases cf1 with
        | Continue _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
        | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
      | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
    have h_obody : ∀ (x : fictionet_proto_link.ndp.Message R) r1 x1,
        fictionet_proto_link.ndp.Message.option_body inst x b = ok (r1, x1) → x1.total = x.total := by
      intro x r1 x1 hk
      unfold fictionet_proto_link.ndp.Message.option_body at hk
      obtain ⟨⟨_, _⟩, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf, _, hk⟩ := bind_eq_ok_iff hk
      cases cf with
      | Continue v => cases v <;> (obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl)
      | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
    have h_fin : ∀ (x : fictionet_proto_link.ndp.Message R) opt r1 x1,
        fictionet_proto_link.ndp.Message.finish_option inst x opt = ok (r1, x1) → x1.total = x.total := by
      intro x opt r1 x1 hk
      unfold fictionet_proto_link.ndp.Message.finish_option at hk
      obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨cf, _, hk⟩ := bind_eq_ok_iff hk
      cases cf with
      | Continue v =>
        rcases v with ⟨_, del⟩
        cases del with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
        | true => simp only [↓reduceIte] at hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
      | Break _ => obtain ⟨_, _, hk⟩ := bind_eq_ok_iff hk; obtain ⟨-, rfl⟩ := ok_prod_inj hk; rfl
    have h_after : ∀ (u1 : fictionet_proto_link.ndp.Message R) (r0 : core.result.Result Unit fictionet_proto_link.ndp.Error),
        u1.total = u.total →
        (do
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
          match cf with
          | .Continue _ =>
            let o ← lift (Usize.checked_add u1.option_have 1#usize)
            let r1 ← core.option.Option.ok_or o fictionet_proto_link.ndp.Error.Length
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val =>
              if (val >= 2#usize) && (val = u1.option_size) then
                let (r2, u2) ← fictionet_proto_link.ndp.Message.finish_option inst
                  { u1 with option_have := val } u1.option
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | .Continue _ => ok (core.result.Result.Ok (), u2)
                | .Break residual =>
                  let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
                  ok (r3, u2)
              else ok (core.result.Result.Ok (), { u1 with option_have := val })
            | .Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
              ok (r2, u1)
          | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame fictionet_proto_link.ndp.Error) residual
            ok (r1, u1)) = ok (r, u') → u'.total = u.total := by
      intro u1 r0 ht hm
      obtain ⟨cf, _, hm⟩ := bind_eq_ok_iff hm
      cases cf with
      | Break _ => obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ht
      | Continue _ =>
        dsimp only [lift] at hm; rw [Std.bind_ok] at hm
        obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨cf1, _, hm⟩ := bind_eq_ok_iff hm
        cases cf1 with
        | Break _ => obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ht
        | Continue val =>
          by_cases hcond : ((val >= 2#usize) && (val = u1.option_size)) = true
          · simp only [hcond, ↓reduceIte] at hm
            obtain ⟨⟨_, u2⟩, hfin, hm⟩ := bind_eq_ok_iff hm
            obtain ⟨cf2, _, hm⟩ := bind_eq_ok_iff hm
            cases cf2 with
            | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact (h_fin _ _ _ _ hfin).trans ht
            | Break _ => obtain ⟨_, _, hm⟩ := bind_eq_ok_iff hm; obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact (h_fin _ _ _ _ hfin).trans ht
          · simp only [hcond, ↓reduceIte] at hm
            obtain ⟨-, rfl⟩ := ok_prod_inj hm; exact ht
    unfold fictionet_proto_link.ndp.Message.option_byte at ho
    cases hhv : u.option_have.val with
    | zero =>
      simp only [hhv] at ho; obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
      exact h_after u1 r0 (h_okind u r0 u1 h1) ho
    | succ k =>
      cases k with
      | zero =>
        simp only [hhv] at ho; obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
        exact h_after u1 r0 (h_olen u r0 u1 h1) ho
      | succ m =>
        simp only [hhv] at ho; obtain ⟨⟨r0, u1⟩, h1, ho⟩ := bind_eq_ok_iff ho
        exact h_after u1 r0 (h_obody u r0 u1 h1) ho
  have h_hb_tot : ∀ (u : fictionet_proto_link.ndp.Message R) r u',
      fictionet_proto_link.ndp.Message.header_byte inst u b = ok (r, u') → u'.total = u.total := by
    intro u r u' ho
    unfold fictionet_proto_link.ndp.Message.header_byte at ho
    obtain ⟨⟨_, _⟩, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨cf, _, ho⟩ := bind_eq_ok_iff ho
    cases cf with
    | Break _ => obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; rfl
    | Continue v =>
      cases v with
      | none => obtain ⟨-, rfl⟩ := ok_prod_inj ho; rfl
      | some hdr =>
        obtain ⟨⟨_, u1⟩, hacc, ho⟩ := bind_eq_ok_iff ho
        have hacc_t : u1.total = u.total := by
          unfold fictionet_proto_link.ndp.Message.accept_header at hacc
          obtain ⟨_, _, hacc⟩ := bind_eq_ok_iff hacc; obtain ⟨cf2, _, hacc⟩ := bind_eq_ok_iff hacc
          cases cf2 with
          | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj hacc; rfl
          | Break _ => obtain ⟨_, _, hacc⟩ := bind_eq_ok_iff hacc; obtain ⟨-, rfl⟩ := ok_prod_inj hacc; rfl
        obtain ⟨cf1, _, ho⟩ := bind_eq_ok_iff ho
        cases cf1 with
        | Continue _ => obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact hacc_t
        | Break _ => obtain ⟨_, _, ho⟩ := bind_eq_ok_iff ho; obtain ⟨-, rfl⟩ := ok_prod_inj ho; exact hacc_t
  split at hadv
  · rw [h_ob_tot _ _ _ hadv]; exact hval
  · rw [h_hb_tot _ _ _ hadv]; exact hval

/-- `parse.pull_loop` for `ndp.Message` on a `Piece Borrowed` agrees with `LinkNdDrive.step`
when the fold of `LinkNdDrive.step` over the remaining input terminates cleanly. -/
theorem pull_loop_stop {P I : Type} (PI : fictionet_codec.parse.Bytewise P)
    (src : fictionet_codec.machine.Source I U8) (s : P) (i : I) (did : Bool) :
    fictionet_codec.parse.pull_loop PI src s i did false = ok (s, i, did) := by
  rw [fictionet_codec.parse.pull_loop]; rfl

end LinkLayerReceive

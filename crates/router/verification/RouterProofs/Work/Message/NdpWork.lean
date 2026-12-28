import RouterProofs.Work.Common
import RouterProofs.Work.Message.NdpFeed
import RouterProofs.Work.Header.ProtoWork

/-! # Work bounds for NDP Redirect encoding (`ndp.PutMessage.new`)

Counted step bounds for `parse.Feed.Blanket.feed`, `view.read` on `ndp.Message`,
and `ndp.PutMessage.new` on `ndp.Header.Redirect`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace RouterProofs.Work.Message

open RouterProofs.Work.Common

/-- Fixed per-iteration overhead of `view.read_loop` on `ndp.Message`. -/
noncomputable abbrev viewIterCost : Nat :=
  fictionet_core.Counted.piece.Piece.is_empty.cost +
  fictionet_core.Counted.piece.Piece.impl.start.cost +
  fictionet_codec.Counted.parse.Fed.is_last.cost +
  fictionet_codec.Counted.parse.Fed.found.cost + 8

private def viewMeasure {R : Type} (parser : fictionet_proto_link.ndp.Message R)
    (i i1 : Usize) (ended done1 : Bool) : Nat :=
  if done1 then 0
  else (i1.val - i.val) + (if parser.out.isSome then 1 else 0) + (if ended then 1 else 3)

private theorem piece_skip_le_max {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (input p' : fictionet_core.piece.Piece B) (n : Usize)
    (hok : fictionet_core.piece.Piece.skip inst input n = ok p') :
    p'.end = input.end ∧ p'.start.val ≤ max input.start.val input.end.val := by
  unfold fictionet_core.piece.Piece.skip fictionet_core.piece.Piece.len at hok
  obtain ⟨len, hlen, hok⟩ := Library.bind_ok_inv hok
  simp only [Std.lift, bind_ok, ok.injEq] at hok; subst hok
  simp only [ok.injEq] at hlen; subst hlen
  rw [Library.usize_sat_add_val, core.cmp.impls.OrdUsize.min_val, Library.usize_saturating_sub_val]
  exact ⟨rfl, by omega⟩

private theorem piece_take_byte_le_max {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (input p' : fictionet_core.piece.Piece B) (o : Option U8)
    (hok : fictionet_core.piece.Piece.take_byte inst input = ok (o, p')) :
    p'.end = input.end ∧ p'.start.val ≤ max input.start.val input.end.val := by
  unfold fictionet_core.piece.Piece.take_byte fictionet_core.piece.Piece.is_empty at hok
  obtain ⟨emp, hemp, hok⟩ := Library.bind_ok_inv hok
  cases emp with
  | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok; exact ⟨rfl, by omega⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    have hlt : input.start.val < input.end.val := by simp only [ok.injEq, decide_eq_false_iff_not] at hemp; scalar_tac
    obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
    obtain ⟨og, _, hok⟩ := Library.bind_ok_inv hok
    cases og with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok; exact ⟨rfl, by omega⟩
    | some _ =>
      simp only [Std.lift, bind_ok] at hok
      cases hca : Usize.checked_add input.start 1#usize with
      | none => rw [hca] at hok; simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok; exact ⟨rfl, by omega⟩
      | some st =>
        rw [hca] at hok; simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
        have hst : st.val = input.start.val + 1 := by
          have hc := Usize.checked_add_bv_spec input.start 1#usize
          rw [hca] at hc; obtain ⟨-, hst', -⟩ := hc; simp at hst' ⊢; omega
        dsimp only; exact ⟨rfl, by omega⟩

private theorem feed_loop_start_le_max {R B : Type}
    (rinst : fictionet_proto_link.ndp.ReceiverView R) (ainst : core.convert.AsRef B (Slice U8)) :
    ∀ s input did going res,
      fictionet_codec.parse.Feed.Blanket.feed_loop
        (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise rinst)
        ainst s input did going = ok res →
      res.2.2.end = input.end ∧ res.2.2.start.val ≤ max input.start.val input.end.val := by
  apply fictionet_codec.parse.Feed.Blanket.feed_loop.fixpoint_induct
    (motive := fun f => ∀ s input did going res, f s input did going = ok res →
      res.2.2.end = input.end ∧ res.2.2.start.val ≤ max input.start.val input.end.val)
  · exact Loop.answers_admissible4 _
  · intro _ ih s input did going res hrun
    cases going with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrun; subst hrun; dsimp only; exact ⟨rfl, by omega⟩
    | true =>
      simp only [↓reduceIte] at hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨emp, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨⟨s1, input1, did1⟩, hmid, hrun⟩ := Library.bind_ok_inv hrun
      simp only [uncurry_apply_pair] at hrun
      have hm1 : input1.end = input.end ∧ input1.start.val ≤ max input.start.val input.end.val := by
        cases emp with
        | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hmid; obtain ⟨_, rfl, _⟩ := hmid; exact ⟨rfl, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hmid
          obtain ⟨⟨taken, _⟩, _, hmid⟩ := Library.bind_ok_inv hmid
          simp only [uncurry_apply_pair] at hmid
          obtain ⟨in2, hin2, hmid⟩ := Library.bind_ok_inv hmid
          obtain ⟨_, _, hmid⟩ := Library.bind_ok_inv hmid
          simp only [ok.injEq, Prod.mk.injEq] at hmid; obtain ⟨_, rfl, _⟩ := hmid
          exact piece_skip_le_max ainst input in2 taken hin2
      obtain ⟨b1, _, hrun⟩ := Library.bind_ok_inv hrun
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hrun
        have hr := ih s1 input1 did1 false res hrun; exact ⟨hr.1.trans hm1.1, by rw [hm1.1] at hr; omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨⟨o, input2⟩, htk, hrun⟩ := Library.bind_ok_inv hrun
        simp only [uncurry_apply_pair] at hrun
        have hm2 := piece_take_byte_le_max ainst input1 input2 o htk
        cases o with
        | none =>
          have hr := ih s1 input2 did1 false res hrun
          exact ⟨hr.1.trans (hm2.1.trans hm1.1), by rw [hm2.1, hm1.1] at hr; rw [hm1.1] at hm2; omega⟩
        | some _ =>
          obtain ⟨s2, _, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨b2, _, hrun⟩ := Library.bind_ok_inv hrun
          have hr := ih s2 input2 true (!b2) res hrun
          exact ⟨hr.1.trans (hm2.1.trans hm1.1), by rw [hm2.1, hm1.1] at hr; rw [hm1.1] at hm2; omega⟩

private theorem ndp_next_clears_out {R : Type}
    (rinst : fictionet_proto_link.ndp.ReceiverView R)
    (p1 p2 : fictionet_proto_link.ndp.Message R)
    (o : Option (core.result.Result (fictionet_codec.parse.Fed fictionet_proto_link.ndp.Event)
      fictionet_proto_link.ndp.Error))
    (hok : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError.next
      rinst p1 = ok (o, p2)) :
    p2.out = none ∧
    (∀ fed, o = some (.Ok fed) → p1.out = some (.Ok fed) ∨ fed = .Last .End) := by
  unfold fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError.next at hok
  rw [Library.option_take] at hok; simp only [uncurry_apply_pair] at hok
  cases hout : p1.out with
  | none =>
    rw [hout] at hok; dsimp only at hok
    cases he : p1.ended with
    | true =>
      simp only [he, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
      exact ⟨rfl, fun _ h => Or.inr (by cases h; rfl)⟩
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
      exact ⟨rfl, fun _ h => by cases h⟩
  | some v =>
    rw [hout] at hok; simp only [ok.injEq, Prod.mk.injEq] at hok; obtain ⟨rfl, rfl⟩ := hok
    exact ⟨rfl, fun _ h => Or.inl (by cases h; rfl)⟩

theorem view_read_loop_ndp_work {R V : Type}
    (rinst : fictionet_proto_link.ndp.ReceiverView R)
    (vinst : fictionet_codec.view.View V)
    (parser : fictionet_proto_link.ndp.Message R)
    (input : Slice U8) (fromOff : Usize) (output : V)
    (s : Slice U8) (i i1 start : Usize) (ended done1 : Bool)
    (result : core.result.Result Usize fictionet_proto_link.ndp.Error)
    (hinv : i1.val ≤ s.length) :
    Bounded (fictionet_codec.Counted.view.read_loop
      (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst)
      vinst parser input fromOff output s i i1 start ended done1 result)
      ((if done1 then 0 else (i1.val - i.val) * feedStepCost + (if ended then 1 else 3) * 7) +
       viewMeasure parser i i1 ended done1 * viewIterCost) := by
  generalize hk : viewMeasure parser i i1 ended done1 = k
  induction k using Nat.strong_induction_on generalizing parser output s i i1 start ended done1 result with
  | _ k ih =>
    subst hk
    rw [fictionet_codec.Counted.view.read_loop]
    cases done1 with
    | true =>
      simp only [↓reduceIte, viewMeasure]
      exact Bounded.pure_le _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hm_pos : 1 ≤ viewMeasure parser i i1 ended false := by
        unfold viewMeasure
        simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> omega
      have hmul : (viewMeasure parser i i1 ended false - 1) * viewIterCost + viewIterCost =
          viewMeasure parser i i1 ended false * viewIterCost := by
        have := Nat.sub_add_cancel hm_pos
        calc (viewMeasure parser i i1 ended false - 1) * viewIterCost + viewIterCost
          = (viewMeasure parser i i1 ended false - 1 + 1) * viewIterCost := by
              rw [Nat.add_mul, Nat.one_mul]
          _ = viewMeasure parser i i1 ended false * viewIterCost := by
              rw [this]
      refine bounded_of_run fun resOut cTot hrun => ?_
      obtain ⟨_, cTick, cAfterTick, hTick, hrun, hcTot⟩ := Counted.run_bind_inv_explicit hrun
      have hcTick : cTick ≤ 1 := Bounded.tick.run_le hTick
      obtain ⟨⟨progress, parser1, piece⟩, cFeed, cAfterFeed, hFeed, hrun, hcAfterTick⟩ :=
        Counted.run_bind_inv_explicit hrun
      dsimp only at hrun
      have hfc := feed_work_consumed rinst parser { bytes := s, start := i, «end» := i1 }
        hinv (progress, parser1, piece) cFeed hFeed
      dsimp only at hfc
      obtain ⟨hpe_end, hpe_bytes, hpe_le, hcFeed⟩ := hfc
      have hinv' : piece.end.val ≤ piece.bytes.length := by
        rw [hpe_end, hpe_bytes]; exact hinv
      have hfe := (fictionet_codec.Counted.parse.Feed.Blanket.feed.erase
        (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise rinst)
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
        parser { bytes := s, start := i, «end» := i1 } (progress, parser1, piece)).2 ⟨cFeed, hFeed⟩
      unfold fictionet_codec.parse.Feed.Blanket.feed at hfe
      obtain ⟨_, _, hfe⟩ := Library.bind_ok_inv hfe
      have hfp := feed_ndp_step rinst fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
        parser { bytes := s, start := i, «end» := i1 } false _ (progress, parser1, piece) hfe
      have hfm := feed_loop_start_le_max rinst fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
        parser { bytes := s, start := i, «end» := i1 } false _ (progress, parser1, piece) hfe
      dsimp only at hfp hfm
      have hrec_done : ∀ p' out' st' en' res',
          Bounded (fictionet_codec.Counted.view.read_loop
            (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst)
            vinst p' input fromOff out' piece.bytes piece.start piece.end st' en' true res') 0 := by
        intro p' out' st' en' res'
        simpa [viewMeasure] using
          ih 0 (by omega) p' out' piece.bytes piece.start piece.end st' en' true res' hinv' rfl
      have hrec_lt : ∀ p' out' st' en' dn' res',
          viewMeasure p' piece.start piece.end en' dn' < viewMeasure parser i i1 ended false →
          Bounded (fictionet_codec.Counted.view.read_loop
            (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst)
            vinst p' input fromOff out' piece.bytes piece.start piece.end st' en' dn' res')
            ((if dn' then 0 else (i1.val - piece.start.val) * feedStepCost + (if en' then 1 else 3) * 7) +
             (viewMeasure parser i i1 ended false - 1) * viewIterCost) := by
        intro p' out' st' en' dn' res' hmlt
        refine (ih _ hmlt p' out' piece.bytes piece.start piece.end st' en' dn' res' hinv' rfl).mono ?_
        rw [hpe_end]
        have h1 : viewMeasure p' piece.start piece.end en' dn' * viewIterCost ≤
            (viewMeasure parser i i1 ended false - 1) * viewIterCost :=
          Nat.mul_le_mul_right viewIterCost (by omega)
        rw [hpe_end] at h1
        omega
      let bonus : Nat :=
        if piece.start.val < i1.val then 0 else if parser1.out.isNone then 7 else 0
      change cFeed ≤ 2 + (piece.start.val - i.val) * feedStepCost + bonus at hcFeed
      have hcAfterFeed_le : cAfterFeed ≤
          (i1.val - piece.start.val) * feedStepCost +
          ((if ended then 1 else 3) * 7 - bonus) +
          (1 + fictionet_core.Counted.piece.Piece.is_empty.cost + 2 +
            fictionet_core.Counted.piece.Piece.impl.start.cost +
            fictionet_codec.Counted.parse.Fed.is_last.cost +
            fictionet_codec.Counted.parse.Fed.found.cost + 1 +
            (viewMeasure parser i i1 ended false - 1) * viewIterCost) := by
        suffices hb : Bounded _ ((i1.val - piece.start.val) * feedStepCost +
            ((if ended then 1 else 3) * 7 - bonus) +
            (1 + fictionet_core.Counted.piece.Piece.is_empty.cost + 2 +
              fictionet_core.Counted.piece.Piece.impl.start.cost +
              fictionet_codec.Counted.parse.Fed.is_last.cost +
              fictionet_codec.Counted.parse.Fed.found.cost + 1 +
              (viewMeasure parser i i1 ended false - 1) * viewIterCost)) from hb.run_le hrun
        refine (Bounded.bind_dep
          (K₂ := (i1.val - piece.start.val) * feedStepCost +
            ((if ended then 1 else 3) * 7 - bonus) +
            (fictionet_core.Counted.piece.Piece.is_empty.cost + 2 +
              fictionet_core.Counted.piece.Piece.impl.start.cost +
              fictionet_codec.Counted.parse.Fed.is_last.cost +
              fictionet_codec.Counted.parse.Fed.found.cost + 1 +
              (viewMeasure parser i i1 ended false - 1) * viewIterCost))
          (Bounded.storage _) ?_).mono (by omega)
        rintro ⟨o, parser2⟩ _ hnext
        have hnext_ok : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError.next
            rinst parser1 = ok (o, parser2) := Counted.run_storage_ok hnext
        have hno := ndp_next_clears_out rinst parser1 parser2 o hnext_ok
        have hbonus_le : bonus ≤ 7 := by
          dsimp only [bonus]; split <;> [omega; split <;> omega]
        have htail : ∀ (p3 : fictionet_proto_link.ndp.Message R) (en1 dn2 : Bool)
            (res1 : core.result.Result Usize fictionet_proto_link.ndp.Error)
            (outEv : Option (core.result.Result (fictionet_codec.parse.Fed fictionet_proto_link.ndp.Event)
              fictionet_proto_link.ndp.Error)),
            (ended = true → en1 = true) →
            ((dn2 = false ∨ outEv.isSome = true) → p3.out = none) →
            (∀ fed, outEv = some (.Ok fed) →
              (en1 = true ∧ ended = false) ∨ parser1.out = some (.Ok fed) ∨ fed = .Last .End) →
            (outEv = none → dn2 = true ∨ en1 = true ∨ progress = false ∨
              (i.val < piece.start.val ∧ i.val < i1.val)) →
            (bonus > 0 → (outEv = none ∧ dn2 = true) ∨ (en1 = true ∧ ended = false) ∨
              (outEv = none ∧ en1 = true) ∨
              (outEv = some (.Ok (.Last .End))) ∨
              (∃ err, outEv = some (.Err err))) →
            Bounded (counted_do
              let s1 := piece.bytes
              let i2 ← fictionet_core.Counted.piece.Piece.impl.start
                fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 piece
              let used ← _root_.Counted.lift (Std.lift (core.num.Usize.saturating_add fromOff i2))
              match outEv with
              | none =>
                if dn2 then
                  fictionet_codec.Counted.view.read_loop
                    (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst)
                    vinst p3 input fromOff output s1 piece.start piece.end start en1 dn2 res1
                else if en1 then
                  fictionet_codec.Counted.view.read_loop
                    (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst)
                    vinst p3 input fromOff output s1 piece.start piece.end start en1 true (.Ok used)
                else
                  fictionet_codec.Counted.view.read_loop
                    (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst)
                    vinst p3 input fromOff output s1 piece.start piece.end start en1 (¬ progress) (.Ok used)
              | some r =>
                match r with
                | .Ok fed =>
                  let done3 ← fictionet_codec.Counted.parse.Fed.is_last fed
                  let t ← fictionet_codec.Counted.parse.Fed.found fed
                  let output1 ← _root_.Counted.storage
                    ((fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst).«show»
                      vinst p3 t { input, fed := fromOff, «at» := { start, «end» := used } } output)
                  fictionet_codec.Counted.view.read_loop
                    (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst)
                    vinst p3 input fromOff output1 s1 piece.start piece.end used en1 done3 (.Ok used)
                | .Err error =>
                  fictionet_codec.Counted.view.read_loop
                    (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst)
                    vinst p3 input fromOff output s1 piece.start piece.end start en1 true (.Err error))
              ((i1.val - piece.start.val) * feedStepCost +
                ((if ended then 1 else 3) * 7 - bonus) +
                (fictionet_core.Counted.piece.Piece.impl.start.cost +
                 fictionet_codec.Counted.parse.Fed.is_last.cost +
                 fictionet_codec.Counted.parse.Fed.found.cost + 1 +
                 (viewMeasure parser i i1 ended false - 1) * viewIterCost)) := by
          intro p3 en1 dn2 res1 outEv hen_mono hp3out hokEv hnoneEv hbonus_pay
          apply Bounded.mono (K := fictionet_core.Counted.piece.Piece.impl.start.cost +
              ((i1.val - piece.start.val) * feedStepCost +
                ((if ended then 1 else 3) * 7 - bonus) +
                (fictionet_codec.Counted.parse.Fed.is_last.cost +
                 fictionet_codec.Counted.parse.Fed.found.cost + 1 +
                 (viewMeasure parser i i1 ended false - 1) * viewIterCost)))
          · refine Bounded.bind
              (fictionet_core.Counted.piece.Piece.impl.start.bounded
                fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 piece) fun i2 =>
              Bounded.bind_lift fun used _ => ?_
            dsimp only
            cases outEv with
            | none =>
              cases dn2 with
              | true => simp only [↓reduceIte]; exact (hrec_done p3 output start en1 res1).mono (Nat.zero_le _)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases en1 with
                | true => simp only [↓reduceIte]; exact (hrec_done p3 output start true (.Ok used)).mono (Nat.zero_le _)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hprog : progress with
                  | false =>
                    simp only [Bool.false_eq_true, not_false_eq_true, decide_true]
                    exact (hrec_done p3 output start false (.Ok used)).mono (Nat.zero_le _)
                  | true =>
                    simp only [not_true_eq_false, decide_false]
                    have hbon0 : bonus = 0 := by
                      by_contra hnz
                      rcases hbonus_pay (by omega) with h1 | h2 | h3 | h4 | ⟨_, h5⟩
                      · cases h1.2
                      · cases h2.1
                      · cases h3.2
                      · cases h4
                      · cases h5
                    have hst_lt : i.val < piece.start.val ∧ i.val < i1.val := by
                      rcases hnoneEv rfl with h1 | h2 | h3 | h4
                      · cases h1
                      · cases h2
                      · rw [hprog] at h3; cases h3
                      · exact h4
                    have hp3n : p3.out = none := hp3out (Or.inl rfl)
                    have hrl := hrec_lt p3 output start false false (.Ok used) (by
                      unfold viewMeasure; simp only [Bool.false_eq_true, ↓reduceIte, hp3n, Option.isSome_none]; rw [hpe_end]
                      cases ended with
                      | true => cases hen_mono rfl
                      | false => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega)
                    apply Bounded.mono hrl
                    simp only [Bool.false_eq_true, ↓reduceIte, hbon0, Nat.sub_zero]
                    cases ended with
                    | true => cases hen_mono rfl
                    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
            | some r =>
              cases r with
              | Err err => exact (hrec_done p3 output start en1 (.Err err)).mono (Nat.zero_le _)
              | Ok fed =>
                apply Bounded.mono (K := fictionet_codec.Counted.parse.Fed.is_last.cost +
                    (fictionet_codec.Counted.parse.Fed.found.cost +
                      (1 + ((i1.val - piece.start.val) * feedStepCost +
                        ((if ended then 1 else 3) * 7 - bonus) +
                        (viewMeasure parser i i1 ended false - 1) * viewIterCost))))
                · refine Bounded.bind_dep (fictionet_codec.Counted.parse.Fed.is_last.bounded fed) fun done3 c3 hd3 =>
                    Bounded.bind (fictionet_codec.Counted.parse.Fed.found.bounded fed) fun t =>
                    Bounded.bind (Bounded.storage _) fun output1 => ?_
                  cases done3 with
                  | true => exact (hrec_done p3 output1 used en1 (.Ok used)).mono (Nat.zero_le _)
                  | false =>
                    have hd3_ok := (fictionet_codec.Counted.parse.Fed.is_last.erase fed false).2 ⟨c3, hd3⟩
                    have hnot_last : fed ≠ .Last .End := by
                      intro h; subst h; simp [fictionet_codec.parse.Fed.is_last, ok.injEq] at hd3_ok
                    have hrl := hrec_lt p3 output1 used en1 false (.Ok used) (by
                      have hp3n : p3.out = none := hp3out (Or.inr rfl)
                      rcases hokEv fed rfl with ⟨hen1, hend0⟩ | hp1out | hlast
                      · unfold viewMeasure; simp only [Bool.false_eq_true, ↓reduceIte, hp3n, Option.isSome_none, hen1, hend0]
                        rw [hpe_end]; split <;> omega
                      · cases hprog : progress with
                        | true =>
                          have hdec := hfp.2.2.1 hprog
                          have hst_lt : i.val < piece.start.val ∧ i.val < i1.val :=
                            hdec.resolve_left (by decide)
                          unfold viewMeasure; simp only [Bool.false_eq_true, ↓reduceIte, hp3n, Option.isSome_none]; rw [hpe_end]
                          cases ended with
                          | true => have hen1t := hen_mono rfl; simp only [hen1t, ↓reduceIte]; split <;> omega
                          | false => cases en1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> omega
                        | false =>
                          have hpeq := (hfp.2.2.2 hprog).2
                          have hpout : parser.out = some (.Ok fed) := by rw [← hpeq]; exact hp1out
                          unfold viewMeasure; simp only [Bool.false_eq_true, ↓reduceIte, hp3n, Option.isSome_none, hpout, Option.isSome_some]
                          rw [hpe_end]
                          cases ended with
                          | true => have hen1t := hen_mono rfl; simp only [hen1t, ↓reduceIte]; omega
                          | false => cases en1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
                      · exact absurd hlast hnot_last)
                    refine hrl.mono ?_
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    by_cases hbon0 : bonus = 0
                    · rw [hbon0, Nat.sub_zero]
                      cases ended with
                      | true => have hen1t := hen_mono rfl; simp only [hen1t, ↓reduceIte]; omega
                      | false => cases en1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
                    · rcases hbonus_pay (by omega) with h1 | ⟨hen1, hend0⟩ | h3 | h4 | ⟨_, h5⟩
                      · cases h1.1
                      · simp only [hen1, hend0, Bool.false_eq_true, ↓reduceIte]; omega
                      · cases h3.1
                      · exact absurd (by injection h4 with h4'; injection h4') hnot_last
                      · cases h5
                · omega
          · omega
        cases o with
        | some r =>
          dsimp only
          rw [Counted.c_pure_bind_value]
          dsimp only
          have hbon_pay : bonus > 0 → (some r = none ∧ false = true) ∨ (ended = true ∧ ended = false) ∨
              (some r = none ∧ ended = true) ∨
              some r = some (.Ok (.Last .End)) ∨ ∃ err, some r = some (.Err err) := by
            intro hbp
            have hp1n : parser1.out = none := by
              dsimp only [bonus] at hbp
              split at hbp
              · omega
              · cases hp1o : parser1.out with | none => rfl | some _ => simp [hp1o] at hbp
            cases r with
            | Err err => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨err, rfl⟩)))
            | Ok fed =>
              rcases hno.2 fed rfl with h1 | h2
              · rw [hp1n] at h1; cases h1
              · rw [h2]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          have hb := htail parser2 ended false result (some r) id (fun _ => hno.1)
            (fun fed h => by rcases hno.2 fed h with h1 | h2; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h2))
            (fun h => by cases h) hbon_pay
          cases r with
          | Ok _ => dsimp only at hb ⊢; exact hb.mono (by omega)
          | Err _ => dsimp only at hb ⊢; exact hb.mono (by omega)
        | none =>
          dsimp only
          rw [Counted.c_bind_assoc]
          have hprog_lt : progress = false ∨ (i.val < piece.start.val ∧ i.val < i1.val) := by
            cases hprog : progress with
            | false => exact Or.inl rfl
            | true => exact Or.inr ((hfp.2.2.1 hprog).resolve_left (by decide))
          apply Bounded.mono (K := fictionet_core.Counted.piece.Piece.is_empty.cost +
              ((i1.val - piece.start.val) * feedStepCost +
               ((if ended then 1 else 3) * 7 - bonus) +
               (2 + fictionet_core.Counted.piece.Piece.impl.start.cost +
                fictionet_codec.Counted.parse.Fed.is_last.cost +
                fictionet_codec.Counted.parse.Fed.found.cost + 1 +
                (viewMeasure parser i i1 ended false - 1) * viewIterCost)))
          · refine Bounded.bind_dep
              (fictionet_core.Counted.piece.Piece.is_empty.bounded
                fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 piece)
              fun isEmp cEmp hEmp => ?_
            rw [Counted.c_bind_assoc]
            simp only [Counted.c_pure_bind_value]
            have hEmp_ok := (fictionet_core.Counted.piece.Piece.is_empty.erase
              fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 piece isEmp).2 ⟨cEmp, hEmp⟩
            cases isEmp with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Counted.c_pure_bind_value]
              have hlt_p : piece.start.val < i1.val := by
                unfold fictionet_core.piece.Piece.is_empty at hEmp_ok
                simp only [ok.injEq, decide_eq_false_iff_not] at hEmp_ok
                rw [← hpe_end]; scalar_tac
              have hbon0 : bonus = 0 := by simp [bonus, hlt_p]
              have hb := htail parser2 ended false result none id (fun _ => hno.1) (fun _ h => by cases h)
                (fun _ => Or.inr (Or.inr hprog_lt)) (fun hbp => by omega)
              apply Bounded.mono hb; omega
            | true =>
              simp only [↓reduceIte]
              cases hend : ended with
              | true =>
                simp only [↓reduceIte, Counted.c_pure_bind_value]
                have hb := htail parser2 true false result none (fun _ => rfl) (fun _ => hno.1)
                  (fun _ h => by cases h) (fun _ => Or.inr (Or.inl rfl))
                  (fun _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                rw [hend] at hb; simp only [↓reduceIte] at hb; exact hb.mono (by omega)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Counted.c_bind_assoc]
                apply Bounded.mono (K := 1 + ((i1.val - piece.start.val) * feedStepCost +
                    ((if false then 1 else 3) * 7 - bonus) +
                    (1 + fictionet_core.Counted.piece.Piece.impl.start.cost +
                     fictionet_codec.Counted.parse.Fed.is_last.cost +
                     fictionet_codec.Counted.parse.Fed.found.cost + 1 +
                     (viewMeasure parser i i1 false false - 1) * viewIterCost)))
                · refine Bounded.bind (Bounded.storage _) fun ep => ?_
                  rcases ep with ⟨r1, parser4⟩
                  rw [Counted.c_bind_assoc]
                  simp only [Counted.c_pure_bind_value]
                  cases r1 with
                  | Err err =>
                    simp only [Counted.c_pure_bind_value]
                    have hb := htail parser4 true true (.Err err) none (fun _ => rfl)
                      (fun h => by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
                      (fun _ h => by cases h) (fun _ => Or.inl rfl) (fun _ => Or.inl ⟨rfl, rfl⟩)
                    rw [hend] at hb; exact hb.mono (by omega)
                  | Ok _ =>
                    dsimp only
                    rw [Counted.c_bind_assoc]
                    apply Bounded.mono (K := 1 + ((i1.val - piece.start.val) * feedStepCost +
                        ((if false then 1 else 3) * 7 - bonus) +
                        (fictionet_core.Counted.piece.Piece.impl.start.cost +
                         fictionet_codec.Counted.parse.Fed.is_last.cost +
                         fictionet_codec.Counted.parse.Fed.found.cost + 1 +
                         (viewMeasure parser i i1 false false - 1) * viewIterCost)))
                    · refine Bounded.bind_dep (Bounded.storage _) fun np _ hnext4 => ?_
                      rcases np with ⟨out1, parser5⟩
                      simp only [Counted.c_pure_bind_value]
                      have hnext4_ok : fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError.next
                          rinst parser4 = ok (out1, parser5) := Counted.run_storage_ok hnext4
                      have hno4 := ndp_next_clears_out rinst parser4 parser5 out1 hnext4_ok
                      have hb := htail parser5 true false result out1 (fun _ => rfl) (fun _ => hno4.1)
                        (fun _ _ => Or.inl ⟨rfl, hend⟩) (fun _ => Or.inr (Or.inl rfl))
                        (fun _ => Or.inr (Or.inl ⟨rfl, hend⟩))
                      rw [hend] at hb
                      cases out1 with
                      | none => dsimp only at hb ⊢; exact hb
                      | some r => cases r with
                        | Ok _ => dsimp only at hb ⊢; exact hb
                        | Err _ => dsimp only at hb ⊢; exact hb
                    · omega
                · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · omega
      have hbonus_le : bonus ≤ (if ended then 1 else 3) * 7 := by
        dsimp only [bonus]
        cases ended <;> (simp only [Bool.false_eq_true, ↓reduceIte]; split <;> [omega; split <;> omega])
      have htele : (piece.start.val - i.val) * feedStepCost + (i1.val - piece.start.val) * feedStepCost ≤
          (i1.val - i.val) * feedStepCost := by
        rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; have := hfm.2; omega
      have hiter : viewIterCost =
          fictionet_core.Counted.piece.Piece.is_empty.cost + fictionet_core.Counted.piece.Piece.impl.start.cost +
          fictionet_codec.Counted.parse.Fed.is_last.cost + fictionet_codec.Counted.parse.Fed.found.cost + 8 := rfl
      omega

theorem view_read_ndp_work {R V : Type}
    (rinst : fictionet_proto_link.ndp.ReceiverView R)
    (vinst : fictionet_codec.view.View V)
    (parser : fictionet_proto_link.ndp.Message R)
    (input : Slice U8) (fromOff : Usize) (output : V) :
    Bounded (fictionet_codec.Counted.view.read
      (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError rinst)
      vinst parser input fromOff output)
      (1 + fictionet_codec.Counted.parse.rest.cost +
        fictionet_core.Counted.piece.Piece.new.cost +
        input.length * (feedStepCost + viewIterCost) + 4 * viewIterCost + 21) := by
  unfold fictionet_codec.Counted.view.read
  refine (Bounded.bind_tick (K := fictionet_codec.Counted.parse.rest.cost +
      fictionet_core.Counted.piece.Piece.new.cost + input.length * (feedStepCost + viewIterCost) + 4 * viewIterCost + 21)
    ?_).mono (by omega)
  refine (Bounded.bind_dep (K₂ := fictionet_core.Counted.piece.Piece.new.cost +
      input.length * (feedStepCost + viewIterCost) + 4 * viewIterCost + 21)
    (fictionet_codec.Counted.parse.rest.bounded input fromOff) fun s cs hs => ?_).mono (by omega)
  have hs_ok := (fictionet_codec.Counted.parse.rest.erase input fromOff s).2 ⟨cs, hs⟩
  have hs_len : s.length ≤ input.length := by
    unfold fictionet_codec.parse.rest at hs_ok
    obtain ⟨o, ho, hs_ok⟩ := Library.bind_ok_inv hs_ok
    cases o with
    | none => simp only [ok.injEq] at hs_ok; subst hs_ok; simp [Array.to_slice, Slice.length]
    | some bytes =>
      simp only [ok.injEq] at hs_ok; subst hs_ok
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get] at ho
      split at ho
      · simp only [ok.injEq, Option.some.injEq] at ho; subst ho; simp [Slice.length, List.length_drop]
      · simp [ok.injEq] at ho
  refine (Bounded.bind_dep (K₂ := input.length * (feedStepCost + viewIterCost) + 4 * viewIterCost + 21)
    (fictionet_core.Counted.piece.Piece.new.bounded
      fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 s) fun piece c hpiece => ?_).mono (by omega)
  have hpe := (fictionet_core.Counted.piece.Piece.new.erase
    fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 s piece).2 ⟨c, hpiece⟩
  have hpiece_eq : piece.bytes = s ∧ piece.start = 0#usize ∧ piece.end.val = s.length := by
    unfold fictionet_core.piece.Piece.new at hpe
    obtain ⟨s', hs', hpe⟩ := Library.bind_ok_inv hpe
    simp only [ok.injEq] at hpe; subst hpe
    simp only [fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref, ok.injEq] at hs'
    rw [← hs']; exact ⟨rfl, rfl, Slice.len_val s⟩
  have hinv_p : piece.end.val ≤ piece.bytes.length := by rw [hpiece_eq.1, hpiece_eq.2.2]
  refine (view_read_loop_ndp_work rinst vinst parser input fromOff output
    piece.bytes piece.start piece.end fromOff false false (.Ok fromOff) hinv_p).mono ?_
  have hlen_le : piece.end.val - piece.start.val ≤ input.length := by
    rw [hpiece_eq.2.1, hpiece_eq.2.2]; simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero]; exact hs_len
  have hm : viewMeasure parser piece.start piece.end false false ≤ input.length + 4 := by
    unfold viewMeasure; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
  have h1 : (piece.end.val - piece.start.val) * feedStepCost ≤ input.length * feedStepCost :=
    Nat.mul_le_mul_right feedStepCost hlen_le
  have h2 : viewMeasure parser piece.start piece.end false false * viewIterCost ≤
      input.length * viewIterCost + 4 * viewIterCost := by
    calc viewMeasure parser piece.start piece.end false false * viewIterCost
      _ ≤ (input.length + 4) * viewIterCost := Nat.mul_le_mul_right viewIterCost hm
      _ = input.length * viewIterCost + 4 * viewIterCost := Nat.add_mul input.length 4 viewIterCost
  have h3 : input.length * (feedStepCost + viewIterCost) =
      input.length * feedStepCost + input.length * viewIterCost := Nat.mul_add input.length feedStepCost viewIterCost
  simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem slice_get_range_to_opt_len {s : Slice U8} {o : Option (Slice U8)}
    {r : core.ops.range.RangeTo Usize}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) s r = ok o) :
    Option.elim o 0 Slice.length ≤ s.length := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get] at h
  split at h
  · simp only [ok.injEq] at h; rw [← h]; simp [Slice.length]
  · simp only [ok.injEq] at h; rw [← h]; simp

private theorem option_ok_or_len {o : Option (Slice U8)} {e : fictionet_proto_link.ndp.Error}
    {r : core.result.Result (Slice U8) fictionet_proto_link.ndp.Error} :
    core.option.Option.ok_or o e = ok r →
    (match r with | .Ok v => v.length | .Err _ => 0) = Option.elim o 0 Slice.length := by
  intro h; cases o <;> simp only [core.option.Option.ok_or, ok.injEq] at h <;> rw [← h] <;> rfl

private theorem result_branch_continue_len
    {r : core.result.Result (Slice U8) fictionet_proto_link.ndp.Error} {v : Slice U8} :
    core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v) →
    v.length = (match r with | .Ok w => w.length | .Err _ => 0) := by
  intro h; cases r with
  | Ok w => simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq, core.ops.control_flow.ControlFlow.Continue.injEq] at h; rw [h]
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at h

theorem ndp_checksum_work (env : fictionet_proto_link.ndp.Envelope) :
    Bounded (fictionet_proto_link.Counted.ndp.checksum env) 460 := by
  have hconst :
      1 + (0 + (fictionet_codec.Counted.checksum.Internet.new.cost + (151 + (151 + (137 + 0))))) ≤ 460 := by decide
  unfold fictionet_proto_link.Counted.ndp.checksum
  refine (Bounded.bind_tick
    (K := 0 + (fictionet_codec.Counted.checksum.Internet.new.cost + (151 + (151 + (137 + 0))))) ?_).mono (by omega)
  refine Bounded.bind (K₁ := 0)
    (K₂ := fictionet_codec.Counted.checksum.Internet.new.cost + (151 + (151 + (137 + 0)))) ?_ ?_
  · exact Bounded.ite_same (fun _ => Bounded.pure _)
      (fun _ => by cases env.checksum_destination <;> exact Bounded.pure _)
  · intro _
    refine Bounded.bind fictionet_codec.Counted.checksum.Internet.new.bounded fun sum =>
      Bounded.bind_lift fun a _ => Bounded.bind_lift fun s hs => ?_
    have hs16 : s.length = 16 := fictionet_proto_ip.Counted.lifted_array_slice_length a hs
    refine Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum s).mono
      (by rw [hs16] : s.length + 135 ≤ 151)) fun ⟨_, sum1⟩ =>
      Bounded.bind_lift fun a1 _ => Bounded.bind_lift fun s1 hs1 => ?_
    have hs1_16 : s1.length = 16 := fictionet_proto_ip.Counted.lifted_array_slice_length a1 hs1
    refine Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum1 s1).mono
      (by rw [hs1_16] : s1.length + 135 ≤ 151)) fun ⟨_, sum2⟩ => Bounded.bind_lift fun s2 hs2 => ?_
    have hs2_2 : s2.length = 2 :=
      fictionet_proto_ip.Counted.lifted_array_slice_length (Array.make 2#usize [ 0#u8, 58#u8 ]) hs2
    exact Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum2 s2).mono
      (by rw [hs2_2] : s2.length + 135 ≤ 137)) fun ⟨_, sum3⟩ => Bounded.pure sum3

theorem ndp_checksum_value_work (sum : fictionet_codec.checksum.Internet) (len : Usize) :
    Bounded (fictionet_proto_link.Counted.ndp.checksum_value sum len) 290 := by
  have hconst : 1 + (136 + (139 + (fictionet_codec.Counted.checksum.Internet.value.cost + 0))) ≤ 290 := by decide
  unfold fictionet_proto_link.Counted.ndp.checksum_value
  refine (Bounded.bind_tick (K := 136 + (139 + (fictionet_codec.Counted.checksum.Internet.value.cost + 0)))
    ?_).mono (by omega)
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind (K₁ := 136) (K₂ := 139 + (fictionet_codec.Counted.checksum.Internet.value.cost + 0)) ?_ ?_
  · apply Bounded.ite_same
    · intro _; refine Bounded.bind_lift fun s hs => ?_
      have hs1 : s.length = 1 :=
        fictionet_proto_ip.Counted.lifted_array_slice_length (Array.make 1#usize [ 0#u8 ]) hs
      exact (Bounded.bind (K₁ := 136) (K₂ := 0) ((RouterProofs.Work.Header.checksum_internet_run_tight sum s).mono
        (by rw [hs1] : s.length + 135 ≤ 136)) fun ⟨_, sum2⟩ => Bounded.pure sum2).mono (Nat.le_refl 136)
    · intro _; exact Bounded.pure_le _ _
  · intro sum1
    refine Bounded.bind_lift fun a _ => Bounded.bind_lift fun s hs => ?_
    have hs4 : s.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length a hs
    exact Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum1 s).mono
      (by rw [hs4] : s.length + 135 ≤ 139)) fun ⟨_, sum2⟩ =>
      Bounded.bind (fictionet_codec.Counted.checksum.Internet.value.bounded sum2) fun _ => Bounded.pure _

theorem ndp_raw_receiver_work (env : fictionet_proto_link.ndp.Envelope) :
    Bounded (fictionet_proto_link.Counted.ndp.MessageRawReceiver.raw env) 470 := by
  have hcs := ndp_checksum_work env
  have hwr : Bounded (fictionet_proto_link.Counted.ndp.Message.with_receiver
      fictionet_proto_link.ndp.RawReceiver.Insts.Fictionet_proto_linkNdpReceiverView env none) 465 := by
    unfold fictionet_proto_link.Counted.ndp.Message.with_receiver; bound_done_split
  unfold fictionet_proto_link.Counted.ndp.MessageRawReceiver.raw; bound_done_split

theorem ndp_fixed_emit_redirect_work (target dst : U128) (cs : U16) (room : Slice U8) :
    Bounded (fictionet_proto_link.Counted.ndp.fixed.emit (.Redirect target dst) cs room)
      (fictionet_proto_link.Counted.ndp.fixed.Redirect.pz_write.cost +
       fictionet_proto_link.Counted.ndp.fixed.written.cost + 80) := by
  have hwr : ∀ r, Bounded
      (fictionet_proto_link.Counted.ndp.fixed.Redirect.Insts.Fictionet_pzIntoBytesArrayU840.write_to_prefix r room)
      (fictionet_proto_link.Counted.ndp.fixed.Redirect.pz_write.cost + 50) := by
    intro r
    unfold fictionet_proto_link.Counted.ndp.fixed.Redirect.Insts.Fictionet_pzIntoBytesArrayU840.write_to_prefix
    have h40 : ∀ (a : Array U8 40#usize) s, (Std.lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 40 :=
      fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
    bound_done_split
  unfold fictionet_proto_link.Counted.ndp.fixed.emit; bound_done_split

/-- Linear upper bound on `ndp.PutMessage.new` for `Redirect` headers. -/
noncomputable abbrev ndpPutRedirectBound (optLen : Nat) : Nat :=
  fictionet_proto_link.Counted.ndp.validate_header.cost +
  fictionet_proto_link.Counted.ndp.sent_header.cost +
  fictionet_proto_link.Counted.ndp.MAX_MESSAGE.cost +
  2 * (fictionet_proto_link.Counted.ndp.fixed.Redirect.pz_write.cost +
       fictionet_proto_link.Counted.ndp.fixed.written.cost + 80) +
  fictionet_codec.Counted.emit.PutBytes.new.cost +
  fictionet_codec.Counted.parse.rest.cost +
  fictionet_core.Counted.piece.Piece.new.cost +
  optLen * (feedStepCost + viewIterCost) + 4 * viewIterCost + 1450

theorem ndp_put_message_new_redirect_work (env : fictionet_proto_link.ndp.Envelope)
    (target dst : U128) (options : Slice U8) :
    Bounded (fictionet_proto_link.Counted.ndp.PutMessage.new env (.Redirect target dst) options)
      (ndpPutRedirectBound options.length) := by
  let feCost : Nat :=
    fictionet_proto_link.Counted.ndp.fixed.Redirect.pz_write.cost +
    fictionet_proto_link.Counted.ndp.fixed.written.cost + 80
  let vrCost : Nat :=
    1 + fictionet_codec.Counted.parse.rest.cost + fictionet_core.Counted.piece.Piece.new.cost +
    options.length * (feedStepCost + viewIterCost) + 4 * viewIterCost + 21
  let bodyCost : Nat :=
    feCost + (fictionet_proto_link.Counted.ndp.MAX_MESSAGE.cost +
      (460 + (175 + (470 + (vrCost + (290 + (feCost + (fictionet_codec.Counted.emit.PutBytes.new.cost + 0))))))))
  unfold fictionet_proto_link.Counted.ndp.PutMessage.new ndpPutRedirectBound
  refine (Bounded.bind_tick (K := fictionet_proto_link.Counted.ndp.validate_header.cost +
    (fictionet_proto_link.Counted.ndp.sent_header.cost + bodyCost)) ?_).mono (by omega)
  dsimp only
  refine Bounded.bind (fictionet_proto_link.Counted.ndp.validate_header.bounded (.Redirect target dst) env)
    fun _ => Bounded.bind_lift fun cf _ => ?_
  cases cf with
  | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
  | Continue _ =>
    refine Bounded.bind (fictionet_proto_link.Counted.ndp.sent_header.bounded (.Redirect target dst) env)
      fun _ => Bounded.bind_lift fun cf1 _ => ?_
    cases cf1 with
    | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
    | Continue _ =>
      apply Bounded.ite_same
      all_goals
        intro _
        refine Bounded.bind_lift fun ⟨s, _⟩ _ =>
          Bounded.bind (ndp_fixed_emit_redirect_work target dst 0#u16 s) fun ⟨_, _⟩ =>
          Bounded.bind_lift fun cf2 _ => ?_
        cases cf2 with
        | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
        | Continue _ =>
          refine Bounded.bind fictionet_proto_link.Counted.ndp.MAX_MESSAGE.bounded fun _ =>
            Bounded.bind_lift fun _ _ => Bounded.ite_same (fun _ => Bounded.pure_le _ _) fun _ => ?_
          refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun cf3 _ => ?_
          cases cf3 with
          | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
          | Continue val1 =>
            refine Bounded.bind (ndp_checksum_work env) fun sum => ?_
            refine Bounded.bind_lift fun s2 hs2 => Bounded.bind_lift fun _ ho1 =>
              Bounded.bind_lift fun _ hr4 => Bounded.bind_lift fun cf4 hcf4 => ?_
            cases cf4 with
            | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
            | Continue val2 =>
              have hs2_len : s2.length = 40 := fictionet_proto_ip.Counted.lifted_array_slice_length _ hs2
              have ho1_len := slice_get_range_to_opt_len ho1
              have hr4_len := option_ok_or_len hr4
              have hval2_len := result_branch_continue_len hcf4
              have hval2_le : val2.length ≤ 40 := by
                rw [hval2_len, hr4_len, ← hs2_len]; exact ho1_len
              refine Bounded.bind ((RouterProofs.Work.Header.checksum_internet_run_tight sum val2).mono
                (Nat.add_le_add_right hval2_le 135 : val2.length + 135 ≤ 175)) fun ⟨_, _⟩ =>
                Bounded.bind (ndp_raw_receiver_work env) fun _ => Bounded.bind_lift fun cf5 _ => ?_
              cases cf5 with
              | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
              | Continue _ =>
                refine Bounded.bind (view_read_ndp_work
                  fictionet_proto_link.ndp.RawReceiver.Insts.Fictionet_proto_linkNdpReceiverView
                  fictionet_proto_link.ndp.Ignore.Insts.Fictionet_codecViewView _ options 0#usize ())
                  fun ⟨_, parser, _⟩ => Bounded.bind_lift fun cf6 _ => ?_
                cases cf6 with
                | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                | Continue _ =>
                  refine Bounded.bind (ndp_checksum_value_work parser.sum val1) fun _ =>
                    Bounded.bind_lift fun cf7 _ => ?_
                  cases cf7 with
                  | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                  | Continue val4 =>
                    refine Bounded.bind_lift fun ⟨s3, _⟩ _ =>
                      Bounded.bind (ndp_fixed_emit_redirect_work target dst val4 s3) fun ⟨_, _⟩ =>
                      Bounded.bind_lift fun cf8 _ => ?_
                    cases cf8 with
                    | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                    | Continue _ =>
                      exact Bounded.bind (fictionet_codec.Counted.emit.PutBytes.new.bounded options)
                        fun _ => Bounded.pure _

end RouterProofs.Work.Message

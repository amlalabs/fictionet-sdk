import RouterProofs.Top.GluePlacesNdWireBase

/-! # Linear `ndwire::read` and Neighbor Advertisement `ndwire::writable` bounds

Proves `places_ndwire_read_work` (`≤ 850 + 32 * p.length`) and
`places_ndwire_writable_na_work` (`≤ 2320`). -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Top

section Helpers
unseal _root_.Counted.Bounded
private theorem bounded_of_run {α : Type _} {t : C α} {K : Nat}
    (h : ∀ r c, t.run = ok (r, c) → c ≤ K) : Bounded t K := h
end Helpers

private theorem feed_start_le_end {T B : Type} (bw : fictionet_codec.parse.Bytewise T)
    (ainst : core.convert.AsRef B (Slice U8))
    (s : T) (input : fictionet_core.piece.Piece B) (res : Bool × T × fictionet_core.piece.Piece B)
    (hle : input.start.val ≤ input.end.val)
    (h : fictionet_codec.parse.Feed.Blanket.feed bw ainst s input = ok res) :
    res.2.2.start.val ≤ input.end.val := by
  have hloop : ∀ (s : T) (inp : fictionet_core.piece.Piece B) (did going : Bool)
      (res : Bool × T × fictionet_core.piece.Piece B),
      fictionet_codec.parse.Feed.Blanket.feed_loop bw ainst s inp did going = ok res →
      inp.start.val ≤ inp.end.val → res.2.2.start.val ≤ inp.end.val := by
    apply fictionet_codec.parse.Feed.Blanket.feed_loop.fixpoint_induct
      (motive := fun f => ∀ (s : T) (inp : fictionet_core.piece.Piece B) (did going : Bool)
        (res : Bool × T × fictionet_core.piece.Piece B),
        f s inp did going = ok res → inp.start.val ≤ inp.end.val → res.2.2.start.val ≤ inp.end.val)
    · exact Loop.answers_admissible4 _
    · intro _ ih s inp did going res hr hle
      cases going with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        obtain rfl := Library.ok_inj hr; exact hle
      | true =>
        simp only [↓reduceIte] at hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨emp, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨⟨s1, inp1, did1⟩, hmid, hr⟩ := Library.bind_ok_inv hr
        simp only [Std.uncurry_apply_pair] at hr
        have h1 : inp1.end = inp.end ∧ inp1.start.val ≤ inp1.end.val := by
          cases emp with
          | true =>
            simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hmid
            obtain ⟨_, rfl, _⟩ := hmid; exact ⟨rfl, hle⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hmid
            obtain ⟨⟨taken, _⟩, _, hmid⟩ := Library.bind_ok_inv hmid
            simp only [Std.uncurry_apply_pair] at hmid
            obtain ⟨inp2, hsk, hmid⟩ := Library.bind_ok_inv hmid
            obtain ⟨_, _, hmid⟩ := Library.bind_ok_inv hmid
            simp only [ok.injEq, Prod.mk.injEq] at hmid
            obtain ⟨_, rfl, _⟩ := hmid
            unfold fictionet_core.piece.Piece.skip fictionet_core.piece.Piece.len at hsk
            obtain ⟨len, hlen, hsk⟩ := Library.bind_ok_inv hsk
            simp only [Std.lift, Std.bind_ok, ok.injEq] at hsk; subst hsk
            have hlv : len.val = inp.end.val - inp.start.val := by
              obtain rfl := Library.ok_inj hlen; exact Library.usize_saturating_sub_val inp.end inp.start
            refine ⟨rfl, ?_⟩
            dsimp only
            rw [Library.usize_sat_add_val, core.cmp.impls.OrdUsize.min_val, hlv]
            omega
        obtain ⟨b1, _, hr⟩ := Library.bind_ok_inv hr
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hr
          have := ih s1 inp1 did1 false res hr h1.2; rw [h1.1] at this; exact this
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hr
          obtain ⟨⟨o, inp2⟩, htb, hr⟩ := Library.bind_ok_inv hr
          simp only [Std.uncurry_apply_pair] at hr
          have h2 : inp2.end = inp1.end ∧ inp2.start.val ≤ inp2.end.val := by
            unfold fictionet_core.piece.Piece.take_byte fictionet_core.piece.Piece.is_empty at htb
            obtain ⟨e2, he2, htb⟩ := Library.bind_ok_inv htb
            cases e2 with
            | true => simp only [↓reduceIte] at htb; obtain ⟨_, rfl⟩ := Library.ok_pair_inj htb; exact ⟨rfl, h1.2⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at htb
              have hlt1 : inp1.start.val < inp1.end.val := by
                simp only [ok.injEq, decide_eq_false_iff_not] at he2; scalar_tac
              obtain ⟨_, _, htb⟩ := Library.bind_ok_inv htb
              obtain ⟨og, _, htb⟩ := Library.bind_ok_inv htb
              cases og with
              | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj htb; exact ⟨rfl, h1.2⟩
              | some _ =>
                simp only [Std.lift, Std.bind_ok] at htb
                cases hck : Usize.checked_add inp1.start 1#usize with
                | none => rw [hck] at htb; obtain ⟨_, rfl⟩ := Library.ok_pair_inj htb; exact ⟨rfl, h1.2⟩
                | some st' =>
                  rw [hck] at htb; obtain ⟨_, rfl⟩ := Library.ok_pair_inj htb
                  have hca := Usize.checked_add_bv_spec inp1.start 1#usize
                  rw [hck] at hca
                  refine ⟨rfl, ?_⟩
                  dsimp only
                  have h1u : (1#usize).val = 1 := by decide
                  have := hca.2.1; omega
          cases o with
          | none =>
            have := ih s1 inp2 did1 false res hr h2.2; rw [h2.1, h1.1] at this; exact this
          | some _ =>
            obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
            have := ih _ inp2 true _ res hr h2.2; rw [h2.1, h1.1] at this; exact this
  unfold fictionet_codec.parse.Feed.Blanket.feed at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  exact hloop s input false _ res h hle

theorem places_ndwire_read_work (role : fictionet_proto_link.ndp.Role) (p : Slice U8) (env : ndwire.Envelope)
    (own : Slice nd.Own) (dests : Slice nd.Dest6) (cache : Slice nd.Neighbour6)
    (routers : Slice nd.Router6) (max_mtu : U32) :
    Bounded (fictionet_layer_link.Counted.ndwire.read_as p env { role, own, dests, cache, routers, max_mtu })
      (850 + 32 * p.length) := by
  have hfeedC : Work.Message.feedStepCost ≤ 16 := by
    unfold Work.Message.feedStepCost; cost_norm; omega
  have hempC : fictionet_core.Counted.piece.Piece.is_empty.cost ≤ 2 := by cost_norm; omega
  have hnewC : fictionet_core.Counted.piece.Piece.new.cost ≤ 2 := by cost_norm; omega
  have hnextC : fictionet_proto_link.Counted.ndp.Message.Insts.Fictionet_codecParseParseEventError.next.cost ≤ 4 := by
    cost_norm; omega
  have hgatC : fictionet_layer_link.Counted.ndwire.gather.cost ≤ 6 := by cost_norm; omega
  have hnonC : fictionet_layer_link.Counted.ndwire.nonce_at.cost ≤ 6 := by cost_norm; omega
  have hloop : ∀ (parser : fictionet_proto_link.ndp.Message ndwire.View)
      (input : fictionet_core.piece.Piece (Slice U8)) (got : ndwire.Gathered) (valid : Bool),
      input.end.val ≤ input.bytes.length →
      (valid = true → parser.done = false ∧ parser.out = none ∧ parser.ended = false) →
      Bounded (fictionet_layer_link.Counted.ndwire.read_as_loop parser input got valid)
        (12 + 32 * (input.end.val - input.start.val)) := by
    intro parser input got valid hinv hp
    generalize hk : (if valid then input.end.val - input.start.val + 1 else 0) = k
    induction k using Nat.strong_induction_on generalizing parser input got valid with
    | _ k ih =>
      subst hk
      rw [fictionet_layer_link.Counted.ndwire.read_as_loop]
      refine (Bounded.bind_dep (K₁ := 2) (K₂ := 10 + 32 * (input.end.val - input.start.val))
        ((fictionet_core.Counted.piece.Piece.is_empty.bounded
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input).mono hempC) ?_).mono (by omega)
      intro b cb hb
      bound_ite
      · rename_i hact
        have hvt : valid = true := by simp at hact; exact hact.1
        have hbf : b = false := by simp at hact; exact hact.2
        subst hvt; subst hbf
        obtain ⟨hpd, hpo, hpe⟩ := hp rfl
        have hlt : input.start.val < input.end.val := by
          have hn := (fictionet_core.Counted.piece.Piece.is_empty.erase
            fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 input false).mpr ⟨cb, hb⟩
          unfold fictionet_core.piece.Piece.is_empty at hn
          simp only [ok.injEq, decide_eq_false_iff_not] at hn; scalar_tac
        refine Bounded.bind_tick_sub ?_ (by omega)
        refine bounded_of_run fun resOut cTot hrun => ?_
        obtain ⟨⟨v1, p2, inp1, got1⟩, cStep, cRest, hStep, hRest, hcTot⟩ :=
          _root_.Counted.run_bind_inv_explicit hrun
        dsimp only at hRest
        unfold fictionet_layer_link.Counted.ndwire.parse_step at hStep
        obtain ⟨_, ct0, cS1, ht0, hStep, hcStep⟩ := _root_.Counted.run_bind_inv_explicit hStep
        have hct0 : ct0 ≤ 1 := Bounded.tick.run_le ht0
        obtain ⟨⟨prog, p1, inp1'⟩, cFeed, cS2, hFeed, hStep, hcS1⟩ :=
          _root_.Counted.run_bind_inv_explicit hStep
        dsimp only at hStep
        have hfc := Work.Message.feed_work_consumed
          ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView parser input hinv (prog, p1, inp1') cFeed hFeed
        dsimp only at hfc
        obtain ⟨hend1, hbytes1, _, hcFeed⟩ := hfc
        have hfe := (fictionet_codec.Counted.parse.Feed.Blanket.feed.erase
          (fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseBytewise
            ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView)
          fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 parser input (prog, p1, inp1')).mpr ⟨cFeed, hFeed⟩
        have hinp1_le : inp1'.start.val ≤ input.end.val :=
          feed_start_le_end _ _ parser input (prog, p1, inp1') (by omega) hfe
        obtain ⟨hadv, hp1e, hp1d⟩ := ndp_feed_step_inv parser input hinv hlt hpd hpo hpe prog p1 inp1' hfe
        obtain ⟨⟨o, p2'⟩, cNext, cS3, hNext, hStep, hcS2⟩ := _root_.Counted.run_bind_inv_explicit hStep
        dsimp only at hStep
        have hcNext : cNext ≤ 4 :=
          ((fictionet_proto_link.Counted.ndp.Message.Insts.Fictionet_codecParseParseEventError.next.bounded
            ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView p1).mono hnextC).run_le hNext
        have hnNext := (fictionet_proto_link.Counted.ndp.Message.Insts.Fictionet_codecParseParseEventError.next.erase
          ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView p1 (o, p2')).mpr ⟨cNext, hNext⟩
        have hp2props : p2'.out = none ∧ p2'.ended = false ∧
            ((∀ e, o ≠ some (.Err e)) → p2'.done = false) := by
          unfold fictionet_proto_link.ndp.Message.Insts.Fictionet_codecParseParseEventError.next at hnNext
          rw [Library.option_take] at hnNext
          simp only [Std.uncurry_apply_pair] at hnNext
          cases ho1 : p1.out with
          | none =>
            rw [ho1] at hnNext
            have hp1df : p1.done = false := by
              cases h' : p1.done with | false => rfl | true => obtain ⟨_, he'⟩ := hp1d h'; rw [ho1] at he'; cases he'
            simp only [hp1e, Bool.false_eq_true, ↓reduceIte] at hnNext
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnNext
            exact ⟨rfl, rfl, fun _ => hp1df⟩
          | some v =>
            rw [ho1] at hnNext
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnNext
            refine ⟨rfl, hp1e, fun hne => ?_⟩
            cases h' : p1.done with
            | false => rfl
            | true =>
              obtain ⟨e', he'⟩ := hp1d h'; rw [ho1] at he'; obtain rfl := Option.some.inj he'
              exact absurd rfl (hne e')
        have hstep_tail : cS3 ≤ 6 ∧ inp1 = inp1' ∧ p2 = p2' ∧
            (v1 = true → p2.done = false ∧ p2.out = none ∧ p2.ended = false) := by
          cases o with
          | none =>
            obtain ⟨heq, hc3⟩ := _root_.Counted.run_pure_value_ok hStep
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
            exact ⟨by omega, rfl, rfl, fun _ => ⟨hp2props.2.2 (fun _ => by simp), hp2props.1, hp2props.2.1⟩⟩
          | some r =>
            cases r with
            | Err e =>
              obtain ⟨heq, hc3⟩ := _root_.Counted.run_pure_value_ok hStep
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
              exact ⟨by omega, rfl, rfl, fun h => by cases h⟩
            | Ok f =>
              obtain ⟨ev, ce, cS4, hev, hStep, hcS3a⟩ := _root_.Counted.run_bind_inv_explicit hStep
              have hce : ce = 0 := by cases f <;> exact (_root_.Counted.run_pure_value_ok hev).2
              obtain ⟨_, cg, cS5, hg, hStep, hcS4⟩ := _root_.Counted.run_bind_inv_explicit hStep
              have hcg : cg ≤ 6 := ((fictionet_layer_link.Counted.ndwire.gather.bounded got ev).mono hgatC).run_le hg
              obtain ⟨heq, hc5⟩ := _root_.Counted.run_pure_value_ok hStep
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
              exact ⟨by omega, rfl, rfl, fun _ => ⟨hp2props.2.2 (fun _ => by simp), hp2props.1, hp2props.2.1⟩⟩
        obtain ⟨hcS3, rfl, rfl, hv1p⟩ := hstep_tail
        have hinv1 : inp1.end.val ≤ inp1.bytes.length := by rw [hend1, hbytes1]; exact hinv
        have hrec : cRest ≤ (if inp1.start.val < input.end.val then 12 else 2) +
            32 * (input.end.val - inp1.start.val) := by
          by_cases hlt1 : inp1.start.val < input.end.val
          · rw [ite_eq_left hlt1]
            have hdec : (if v1 then inp1.end.val - inp1.start.val + 1 else 0) <
                input.end.val - input.start.val + 1 := by
              rw [hend1]; split <;> omega
            have hr := (ih _ hdec p2 inp1 got1 v1 hinv1 hv1p rfl).run_le hRest
            rw [hend1] at hr; exact hr
          · rw [ite_eq_right hlt1]
            rw [fictionet_layer_link.Counted.ndwire.read_as_loop.eq_def] at hRest
            obtain ⟨b2, cb2, cR2, hb2, hRest2, hcR1⟩ := _root_.Counted.run_bind_inv_explicit hRest
            have hcb2 : cb2 ≤ 2 :=
              ((fictionet_core.Counted.piece.Piece.is_empty.bounded
                fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 inp1).mono hempC).run_le hb2
            have hb2t : b2 = true := by
              have hn := (fictionet_core.Counted.piece.Piece.is_empty.erase
                fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 inp1 b2).mpr ⟨cb2, hb2⟩
              unfold fictionet_core.piece.Piece.is_empty at hn
              have hge : inp1.start ≥ inp1.end := by rw [hend1]; scalar_tac
              simp only [hge, decide_true, ok.injEq] at hn; exact hn.symm
            subst hb2t
            simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hRest2
            obtain ⟨_, hcR2⟩ := _root_.Counted.run_pure_value_ok hRest2; omega
        have hmul_feed : (inp1.start.val - input.start.val) * Work.Message.feedStepCost ≤
            16 * (inp1.start.val - input.start.val) := by
          have := Nat.mul_le_mul_left (inp1.start.val - input.start.val) hfeedC; omega
        by_cases hlt1 : inp1.start.val < input.end.val
        · simp only [hlt1, ↓reduceIte] at hcFeed hrec; omega
        · simp only [hlt1, ↓reduceIte] at hcFeed hrec
          have hbon : (if p1.out.isNone then 7 else 0) ≤ 7 := by split <;> omega
          omega
      · exact Bounded.pure_le _ _
  have hrec_w : ∀ env rx, Bounded (fictionet_proto_link.Counted.ndp.Message.receiving
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView env rx) 465 := by
    intro env rx
    unfold fictionet_proto_link.Counted.ndp.Message.receiving fictionet_proto_link.Counted.ndp.Message.with_receiver
    refine Bounded.bind_tick_sub ?_ (by omega)
    refine Bounded.bind_tick_sub ?_ (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · refine (Bounded.bind (Work.Message.ndp_checksum_work env) fun _ => Bounded.pure _).mono ?_; omega
  have hend_w : ∀ p', Bounded (fictionet_proto_link.Counted.ndp.Message.Insts.Fictionet_codecParseParseEventError.end
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView p') 295 := by
    intro p'
    unfold fictionet_proto_link.Counted.ndp.Message.Insts.Fictionet_codecParseParseEventError.end
    refine Bounded.bind_tick_sub ?_ (by omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · bound_ite
      · bound_ite
        · exact Bounded.pure_le _ _
        · bound_ite
          · exact Bounded.pure_le _ _
          · refine Bounded.bind_sub (Work.Message.ndp_checksum_value_work p'.sum p'.total)
              (fun _ _ _ => ?_) (by omega)
            apply Bounded.bind_lift; intro cf _
            cases cf with
            | Continue _ => dsimp only; bound_ite <;> exact Bounded.pure_le _ _
            | Break _ => apply Bounded.bind_lift; intro _ _; exact Bounded.pure_le _ _
      · exact Bounded.pure_le _ _
  unfold fictionet_layer_link.Counted.ndwire.read_as
  refine Bounded.bind_tick_sub ?_ (by omega)
  apply Bounded.bind_lift; intro _ _
  refine Bounded.bind_sub (hrec_w _ _) (fun r cr hr => ?_) (by omega)
  cases r with
  | Err _ => exact Bounded.pure_le _ _
  | Ok m =>
    have hm_init : m.done = false ∧ m.out = none ∧ m.ended = false := by
      have hn := (fictionet_proto_link.Counted.ndp.Message.receiving.erase
        ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView _ _ (.Ok m)).mpr ⟨cr, hr⟩
      unfold fictionet_proto_link.ndp.Message.receiving fictionet_proto_link.ndp.Message.with_receiver at hn
      split at hn
      · simp at hn
      · obtain ⟨_, _, hn⟩ := Library.bind_ok_inv hn
        simp only [ok.injEq, core.result.Result.Ok.injEq] at hn
        subst hn; exact ⟨rfl, rfl, rfl⟩
    apply Bounded.bind_lift; intro icmp hicmp
    have hicmp_le : icmp.length ≤ p.length := by have := _root_.Counted.len_index_range hicmp; omega
    refine Bounded.bind_sub
      ((fictionet_core.Counted.piece.Piece.new.bounded
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 icmp).mono hnewC)
      (fun inp cinp hinp => ?_) (by omega)
    have hinp_spec : inp.end.val ≤ inp.bytes.length ∧ inp.end.val - inp.start.val ≤ p.length := by
      have hn := (fictionet_core.Counted.piece.Piece.new.erase
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 icmp inp).mpr ⟨cinp, hinp⟩
      unfold fictionet_core.piece.Piece.new at hn
      obtain ⟨s0, hs0, hn⟩ := Library.bind_ok_inv hn
      change ok icmp = ok s0 at hs0; obtain rfl := Library.ok_inj hs0
      obtain rfl := Library.ok_inj hn
      dsimp only; rw [Slice.len_val]; omega
    refine Bounded.bind_sub
      ((hloop m inp _ true hinp_spec.1 (fun _ => hm_init)).mono (K' := 12 + 32 * p.length) (by
        have := Nat.mul_le_mul_left 32 hinp_spec.2; omega))
      (fun res _ _ => ?_) (by omega)
    rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, got, _⟩
    dsimp only
    bound_ite
    · refine Bounded.bind_sub (hend_w _) (fun p1 _ _ => ?_) (by omega)
      rcases p1 with ⟨r1, parser⟩; dsimp only
      cases r1 with
      | Err _ => exact Bounded.pure_le _ _
      | Ok _ =>
        refine Bounded.bind_sub
          ((fictionet_proto_link.Counted.ndp.Message.Insts.Fictionet_codecParseParseEventError.next.bounded
            ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView parser).mono hnextC)
          (fun p2 _ _ => ?_) (by omega)
        rcases p2 with ⟨o2, _⟩; dsimp only
        cases o2 with
        | none => exact Bounded.pure_le _ _
        | some r2 =>
          cases r2 with
          | Err _ => exact Bounded.pure_le _ _
          | Ok f2 =>
            cases f2 with
            | More _ => exact Bounded.pure_le _ _
            | Last e1 =>
              cases e1 with
              | Header _ => exact Bounded.pure_le _ _
              | Option _ => exact Bounded.pure_le _ _
              | End =>
                refine Bounded.bind_sub
                  ((fictionet_layer_link.Counted.ndwire.nonce_at.bounded icmp got.nonce_start got.nonce_end).mono hnonC)
                  (fun _ _ _ => ?_) (by omega)
                cases got.header <;> exact Bounded.pure_le _ _
    · exact Bounded.pure_le _ _

/-! ## 3. `ndwire::writable` bound for Neighbor Advertisement (`≤ 2400`) -/

private theorem places_ndp_fixed_emit_na_work (r s o : Bool) (target : U128) (cs : U16) (room : Slice U8) :
    Bounded (fictionet_proto_link.Counted.ndp.fixed.emit (.NeighborAdvertisement r s o target) cs room)
      (fictionet_proto_link.Counted.ndp.fixed.Neighbor.pz_write.cost +
       fictionet_proto_link.Counted.ndp.fixed.written.cost + 50) := by
  have hwr : ∀ n, Bounded
      (fictionet_proto_link.Counted.ndp.fixed.Neighbor.Insts.Fictionet_pzIntoBytesArrayU824.write_to_prefix n room)
      (fictionet_proto_link.Counted.ndp.fixed.Neighbor.pz_write.cost + 30) := by
    intro n
    unfold fictionet_proto_link.Counted.ndp.fixed.Neighbor.Insts.Fictionet_pzIntoBytesArrayU824.write_to_prefix
    have h24 : ∀ (a : Array U8 24#usize) sl,
        (Std.lift (Array.to_slice a) : Result (Slice U8)) = ok sl → sl.length = 24 :=
      fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
    bound_done_split
  unfold fictionet_proto_link.Counted.ndp.fixed.emit
  bound_done_split

private theorem places_ndp_put_na_work (env : fictionet_proto_link.ndp.Envelope)
    (r s o : Bool) (target : U128) (options : Slice U8) (hopt : options.length ≤ 8) :
    Bounded (fictionet_proto_link.Counted.ndp.PutMessage.new env
      (.NeighborAdvertisement r s o target) options) 2250 := by
  have hcost : fictionet_proto_link.Counted.ndp.validate_header.cost +
      fictionet_proto_link.Counted.ndp.sent_header.cost +
      fictionet_proto_link.Counted.ndp.MAX_MESSAGE.cost +
      2 * (fictionet_proto_link.Counted.ndp.fixed.Neighbor.pz_write.cost +
           fictionet_proto_link.Counted.ndp.fixed.written.cost + 50) +
      fictionet_codec.Counted.emit.PutBytes.new.cost +
      fictionet_codec.Counted.parse.rest.cost +
      fictionet_core.Counted.piece.Piece.new.cost +
      8 * (Work.Message.feedStepCost + Work.Message.viewIterCost) +
      4 * Work.Message.viewIterCost + 1450 ≤ 2250 := by
    unfold Work.Message.feedStepCost Work.Message.viewIterCost; cost_norm; omega
  have hget_to : ∀ (sl : Slice U8) (o' : Option (Slice U8)) (rg : core.ops.range.RangeTo Usize),
      core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) sl rg = ok o' →
      Option.elim o' 0 Slice.length ≤ sl.length := by
    intro sl o' rg h
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get] at h
    split at h
    · obtain rfl := Library.ok_inj h
      simp only [Option.elim, Slice.length, Slice.from_val, List.slice_length]; omega
    · obtain rfl := Library.ok_inj h; exact Nat.zero_le _
  have hok_or : ∀ (o' : Option (Slice U8)) (e : fictionet_proto_link.ndp.Error)
      (res : core.result.Result (Slice U8) fictionet_proto_link.ndp.Error),
      core.option.Option.ok_or o' e = ok res →
      (match res with | .Ok v => v.length | .Err _ => 0) = Option.elim o' 0 Slice.length := by
    intro o' e res h; cases o' <;> simp only [core.option.Option.ok_or, ok.injEq] at h <;> rw [← h] <;> rfl
  have hbranch : ∀ (res : core.result.Result (Slice U8) fictionet_proto_link.ndp.Error) (v : Slice U8),
      core.result.Result.Insts.CoreOpsTry.branch res = ok (.Continue v) →
      v.length = (match res with | .Ok w => w.length | .Err _ => 0) := by
    intro res v h; cases res with
    | Ok w => simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq,
        core.ops.control_flow.ControlFlow.Continue.injEq] at h; rw [h]
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at h
  let feCost : Nat :=
    fictionet_proto_link.Counted.ndp.fixed.Neighbor.pz_write.cost +
    fictionet_proto_link.Counted.ndp.fixed.written.cost + 50
  let vrCost : Nat :=
    1 + fictionet_codec.Counted.parse.rest.cost + fictionet_core.Counted.piece.Piece.new.cost +
    options.length * (Work.Message.feedStepCost + Work.Message.viewIterCost) +
    4 * Work.Message.viewIterCost + 21
  let bodyCost : Nat :=
    feCost + (fictionet_proto_link.Counted.ndp.MAX_MESSAGE.cost +
      (460 + (175 + (470 + (vrCost + (290 + (feCost + (fictionet_codec.Counted.emit.PutBytes.new.cost + 0))))))))
  unfold fictionet_proto_link.Counted.ndp.PutMessage.new
  refine (Bounded.bind_tick (K := fictionet_proto_link.Counted.ndp.validate_header.cost +
    (fictionet_proto_link.Counted.ndp.sent_header.cost + bodyCost)) ?_).mono (by
      have := Nat.mul_le_mul_right (Work.Message.feedStepCost + Work.Message.viewIterCost) hopt; omega)
  dsimp only
  refine Bounded.bind (fictionet_proto_link.Counted.ndp.validate_header.bounded (.NeighborAdvertisement r s o target) env)
    fun _ => Bounded.bind_lift fun cf _ => ?_
  cases cf with
  | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
  | Continue _ =>
    refine Bounded.bind (fictionet_proto_link.Counted.ndp.sent_header.bounded (.NeighborAdvertisement r s o target) env)
      fun _ => Bounded.bind_lift fun cf1 _ => ?_
    cases cf1 with
    | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
    | Continue _ =>
      apply Bounded.ite_same
      all_goals
        intro _
        refine Bounded.bind_lift fun ⟨sl, _⟩ _ =>
          Bounded.bind (places_ndp_fixed_emit_na_work r s o target 0#u16 sl) fun ⟨_, _⟩ =>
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
            refine Bounded.bind (Work.Message.ndp_checksum_work env) fun sum => ?_
            refine Bounded.bind_lift fun s2 hs2 => Bounded.bind_lift fun _ ho1 =>
              Bounded.bind_lift fun _ hr4 => Bounded.bind_lift fun cf4 hcf4 => ?_
            cases cf4 with
            | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
            | Continue val2 =>
              have hs2_len : s2.length = 40 := fictionet_proto_ip.Counted.lifted_array_slice_length _ hs2
              have ho1_len := hget_to _ _ _ ho1
              have hr4_len := hok_or _ _ _ hr4
              have hval2_len := hbranch _ _ hcf4
              have hval2_le : val2.length ≤ 40 := by rw [hval2_len, hr4_len, ← hs2_len]; exact ho1_len
              refine Bounded.bind ((Work.Header.checksum_internet_run_tight sum val2).mono
                (Nat.add_le_add_right hval2_le 135 : val2.length + 135 ≤ 175)) fun ⟨_, _⟩ =>
                Bounded.bind (Work.Message.ndp_raw_receiver_work env) fun _ => Bounded.bind_lift fun cf5 _ => ?_
              cases cf5 with
              | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
              | Continue _ =>
                refine Bounded.bind (Work.Message.view_read_ndp_work
                  fictionet_proto_link.ndp.RawReceiver.Insts.Fictionet_proto_linkNdpReceiverView
                  fictionet_proto_link.ndp.Ignore.Insts.Fictionet_codecViewView _ options 0#usize ())
                  fun ⟨_, parser, _⟩ => Bounded.bind_lift fun cf6 _ => ?_
                cases cf6 with
                | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                | Continue _ =>
                  refine Bounded.bind (Work.Message.ndp_checksum_value_work parser.sum val1) fun _ =>
                    Bounded.bind_lift fun cf7 _ => ?_
                  cases cf7 with
                  | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                  | Continue val4 =>
                    refine Bounded.bind_lift fun ⟨s3, _⟩ _ =>
                      Bounded.bind (places_ndp_fixed_emit_na_work r s o target val4 s3) fun ⟨_, _⟩ =>
                      Bounded.bind_lift fun cf8 _ => ?_
                    cases cf8 with
                    | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
                    | Continue _ =>
                      exact Bounded.bind (fictionet_codec.Counted.emit.PutBytes.new.bounded options)
                        fun _ => Bounded.pure _

theorem places_ndwire_writable_na_work (out : ndwire.NdOut) (data : Array U8 6#usize)
    (r s o : Bool) (target : U128) (hh : out.header = .NeighborAdvertisement r s o target) :
    Bounded (fictionet_layer_link.Counted.ndwire.writable out data) 2320 := by
  have hoptC : fictionet_layer_link.Counted.ndwire.six_octet_option.cost ≤ 24 := by cost_norm; omega
  have henvC : fictionet_layer_link.Counted.ndwire.sent_envelope.cost ≤ 12 := by cost_norm; omega
  unfold fictionet_layer_link.Counted.ndwire.writable
  refine Bounded.bind_tick_sub ?_ (by omega)
  have hopt : Bounded (fictionet_layer_link.Counted.ndwire.option_octets out data) 28 := by
    unfold fictionet_layer_link.Counted.ndwire.option_octets
    refine Bounded.bind_tick_sub ?_ (by omega)
    cases out.option <;> first | exact Bounded.pure_le _ _ |
      exact (Bounded.bind (fictionet_layer_link.Counted.ndwire.six_octet_option.bounded _ data)
        fun _ => Bounded.pure _).mono (by omega)
  refine Bounded.bind_sub hopt (fun p _ _ => ?_) (by omega)
  rcases p with ⟨option, len⟩; dsimp only
  refine Bounded.bind_sub (fictionet_layer_link.Counted.ndwire.sent_envelope.bounded out)
    (fun e _ _ => ?_) (by omega)
  apply Bounded.bind_lift; intro sl hsl
  have hle8 : sl.length ≤ 8 := by
    unfold core.array.Array.index at hsl
    have h1 := _root_.Counted.len_index_range_to hsl
    have h2 : option.to_slice.length = 8 := by
      simp only [Slice.length, Array.val_to_slice, option.property]; decide
    omega
  rw [hh]
  refine Bounded.bind_sub (places_ndp_put_na_work e r s o target sl hle8) (fun _ _ _ => ?_) (by omega)
  exact (Bounded.liftT _).mono (Nat.zero_le _)

end RouterProofs.Top

import RouterProofs.Contained.Packets.OptionsRecord
import RouterProofs.Effect.Options.RouteOf

/-! # Composing IPv4 option recording and source-route following

Combines `RecordRel` (from `options.record`) with `RouterAccept.Follows` (from
`options.follow_route`) to establish `RouterAccept.Options (some w) false`,
plus writer retargeting and reflexivity lemmas. -/

open Aeneas Aeneas.Std Result
open fictionet_router FictionetSpec.Ip

set_option autoImplicit false

namespace RouterProofs.Contained.Packets

private theorem drop20_split (l : List U8) (pos sz : Nat) (h20 : 20 ≤ pos) :
    l.drop 20 = (l.drop 20).take (pos - 20) ++ (l.drop pos).take sz ++ l.drop (pos + sz) := by
  have h1 : (l.drop 20).drop (pos - 20) = l.drop pos := by rw [List.drop_drop, Nat.add_sub_cancel' h20]
  have h2 : (l.drop pos).drop sz = l.drop (pos + sz) := by rw [List.drop_drop]
  rw [List.append_assoc, ← h2, List.take_append_drop, ← h1, List.take_append_drop]

private theorem follows_dest_len {w : Option RouterAccept.Writer} {dest o last o' : RouterAccept.Octets}
    (hf : RouterAccept.Follows w dest o last o') : dest.length = 4 → last.length = 4 := by
  induction hf with
  | ends _ => exact id
  | step _ free _ _ ih =>
    intro _
    exact ih (by unfold RouterAccept.slot RouterAccept.part; simp; have := free.2; omega)

private theorem frame_single0' (pos : Nat) (rest : List U8) :
    frameIpv4Options pos (RouterAccept.spec (0#u8 :: rest)) =
      { items := [(pos, .single 0)], padStart := pos + 1, padding := RouterAccept.spec rest, error := none } := by
  rw [RouterAccept.spec, List.map_cons, frameIpv4Options.eq_def]
  simp only [show (⟨(0#u8 : U8).bv⟩ : UInt8).toNat = 0 by decide, ↓reduceIte]; rfl

private theorem frame_single1_cons (pos : Nat) (rest : List U8) :
    frameIpv4Options pos (RouterAccept.spec (1#u8 :: rest)) =
      let r := frameIpv4Options (pos + 1) (RouterAccept.spec rest)
      { r with items := (pos, .single 1) :: r.items } := by
  rw [RouterAccept.spec, List.map_cons, frameIpv4Options.eq_def]
  simp only [show (⟨(1#u8 : U8).bv⟩ : UInt8).toNat ≠ 0 by decide, ↓reduceIte]
  simp only [show (⟨(1#u8 : U8).bv⟩ : UInt8).toNat = 1 by decide, ↓reduceIte]; rfl

private theorem forall2_getElem? {α : Type} {P : α → α → Prop} {l1 l2 : List α}
    (hf : List.Forall₂ P l1 l2) : ∀ {i : Nat} {y : α}, l2[i]? = some y → ∃ x, l1[i]? = some x ∧ P x y := by
  induction hf with
  | nil => intro i y h; simp at h
  | @cons x y' t1 t2 hxy _ ih =>
    intro i y h
    cases i with
    | zero => simp at h; subst h; exact ⟨x, rfl, hxy⟩
    | succ n => exact ih h

/-- `RecordRel` preserves `NoDupOnceItems` since every framed TLV keeps its
exact type and length. -/
theorem recordRel_preserves_noDupOnce {w : RouterAccept.Writer} {opts opts1 : RouterAccept.Octets}
    (hrel : RecordRel w opts opts1) :
    ∀ pos, NoDupOnceItems (frameIpv4Options pos (RouterAccept.spec opts)).items →
      NoDupOnceItems (frameIpv4Options pos (RouterAccept.spec opts1)).items := by
  have hdec_eq : ∀ t len d1 d2,
      (decodeIpv4Option (.tlv t len d1)).onceKind = (decodeIpv4Option (.tlv t len d2)).onceKind ∧
      (decodeIpv4Option (.tlv t len d1)).isSourceRoute = (decodeIpv4Option (.tlv t len d2)).isSourceRoute := fun t len d1 d2 => by
    dsimp only [decodeIpv4Option]; split_ifs <;> simp [Ipv4Option.onceKind, Ipv4Option.isSourceRoute]
  have hcor : ∀ {w : RouterAccept.Writer} {a b : RouterAccept.Octets}, RecordRel w a b →
      ∀ pos, List.Forall₂ (fun x y =>
        (decodeIpv4Option x.2).onceKind = (decodeIpv4Option y.2).onceKind ∧
        (decodeIpv4Option x.2).isSourceRoute = (decodeIpv4Option y.2).isSourceRoute)
        (frameIpv4Options pos (RouterAccept.spec a)).items
        (frameIpv4Options pos (RouterAccept.spec b)).items := by
    intro w a b hr; induction hr with
    | none => intro pos; simp [RouterAccept.spec, frameIpv4Options]
    | ended rest => intro pos; rw [frame_single0']; exact List.Forall₂.cons ⟨rfl, rfl⟩ .nil
    | blank _ ih =>
      intro pos; rw [frame_single1_cons, frame_single1_cons]
      exact List.Forall₂.cons ⟨rfl, rfl⟩ (ih (pos + 1))
    | @wrote o o' rest rest' hopt _ _ hlen h0 h1 _ ih =>
      intro pos
      have hopt' : RouterAccept.IsOption o' :=
        ⟨by have := hopt.1; omega, (by rw [h1, hlen, hopt.2.1]), (by rw [h0]; exact hopt.2.2)⟩
      rw [frame_isOption_cons pos o rest hopt, frame_isOption_cons pos o' rest' hopt', hlen, h0]
      exact List.Forall₂.cons (hdec_eq _ _ _ _) (ih (pos + o.length))
    | @route o rest rest' hopt _ _ ih =>
      intro pos
      rw [frame_isOption_cons pos o rest hopt, frame_isOption_cons pos o rest' hopt]
      exact List.Forall₂.cons ⟨rfl, rfl⟩ (ih (pos + o.length))
  intro pos hnd
  have hf2 := hcor hrel pos
  intro i j pi pj ri rj hij hi hj
  obtain ⟨⟨pi1, ri1⟩, hi1, hok_i, hsr_i⟩ := forall2_getElem? hf2 hi
  obtain ⟨⟨pj1, rj1⟩, hj1, hok_j, hsr_j⟩ := forall2_getElem? hf2 hj
  have := hnd i j pi1 pj1 ri1 rj1 hij hi1 hj1
  rw [hok_i, hok_j, hsr_i, hsr_j] at this; exact this

/-- A `RecordRel` with no source route in `opts1` yields `RouterAccept.Options`. -/
theorem recordRel_to_options_no_route {w : RouterAccept.Writer} {opts opts1 : RouterAccept.Octets}
    (hrel : RecordRel w opts opts1) :
    ∀ (pos : Nat) (dest : RouterAccept.Octets),
      (∀ q op, (q, op) ∈ (frameIpv4Options pos (RouterAccept.spec opts1)).items → (decodeIpv4Option op).isSourceRoute = false) →
      RouterAccept.Options (some w) false dest opts dest opts1 := by
  induction hrel with
  | none => intro _ dest _; exact .none dest
  | ended rest => intro _ dest _; exact .ended dest rest
  | blank _ ih =>
    intro pos dest hnsr
    refine .blank (ih (pos + 1) dest fun q op hm => hnsr q op ?_)
    rw [frame_single1_cons]; exact List.mem_cons_of_mem _ hm
  | @wrote o o' rest rest' hopt hnrt hw hlen h0 h1 _ ih =>
    intro pos dest hnsr
    have hopt' : RouterAccept.IsOption o' :=
      ⟨by have := hopt.1; omega, (by rw [h1, hlen, hopt.2.1]), (by rw [h0]; exact hopt.2.2)⟩
    refine .wrote hopt hnrt (fun h => by cases h) hw (ih (pos + o'.length) dest fun q op hm => hnsr q op ?_)
    rw [frame_isOption_cons pos o' rest' hopt']; exact List.mem_cons_of_mem _ hm
  | @route o rest rest' hopt hrt _ _ =>
    intro pos _ hnsr; exfalso
    rw [frame_isOption_cons pos o rest' hopt] at hnsr
    have hfalse := hnsr pos _ (List.mem_cons_self ..)
    unfold RouterAccept.IsRoute at hrt
    rcases hrt with h131 | h137
    · simp [h131, decodeIpv4Option, Ipv4Option.isSourceRoute] at hfalse
    · simp [h137, decodeIpv4Option, Ipv4Option.isSourceRoute] at hfalse

/-- When `RecordRel w opts opts1` has a single source route `o` (followed to `o'`)
after a route-free prefix `pre1` of `opts1`, replacing `o` with `o'` yields
`RouterAccept.Options (some w) false dest opts last (pre1 ++ o' ++ post1)`. -/
theorem recordRel_to_options_one_route {w : RouterAccept.Writer} {opts opts1 : RouterAccept.Octets}
    (hrel : RecordRel w opts opts1) :
    ∀ (pos : Nat) (dest last : RouterAccept.Octets) (pre1 o o' post1 : RouterAccept.Octets),
      opts1 = pre1 ++ o ++ post1 →
      RouterAccept.IsOption o → RouterAccept.IsRoute o →
      NoDupOnceItems (frameIpv4Options pos (RouterAccept.spec opts1)).items →
      (∀ q op, (q, op) ∈ (frameIpv4Options pos (RouterAccept.spec pre1)).items → (decodeIpv4Option op).isSourceRoute = false) →
      (frameIpv4Options pos (RouterAccept.spec pre1)).error = none →
      (∀ q op, (q, op) ∈ (frameIpv4Options pos (RouterAccept.spec pre1)).items → op ≠ .single 0) →
      RouterAccept.Follows (some w) dest o last o' →
      RouterAccept.Options (some w) false dest opts last (pre1 ++ o' ++ post1) := by
  induction hrel with
  | none =>
    intro _ _ _ _ o _ _ heq hopt
    have hl := congrArg List.length heq; simp only [List.length_nil, List.length_append] at hl
    have := hopt.1; omega
  | ended rest =>
    intro pos _ _ pre1 o _ post1 heq hopt _ _ _ _ hno0 _
    cases pre1 with
    | nil =>
      cases o with
      | nil => have := hopt.1; simp at *
      | cons a l =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        have h0 : RouterAccept.byte (a :: l) 0 = a.val := rfl
        have := hopt.2.2; rw [h0, ← heq.1] at this; exact absurd this (by decide)
    | cons a l =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
      exact absurd rfl (hno0 pos (.single 0) (by rw [frame_single0']; exact List.mem_cons_self ..))
  | @blank rest rest' _ ih =>
    intro pos dest last pre1 o o' post1 heq hopt hrt hnd hpre_nsr hpre_err hno0 hfol
    cases pre1 with
    | nil =>
      cases o with
      | nil => have := hopt.1; simp at *
      | cons a l =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        have h0 : RouterAccept.byte (a :: l) 0 = a.val := rfl
        have := hopt.2.2; rw [h0, ← heq.1] at this; exact absurd this (by decide)
    | cons a l =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, htail⟩ := heq
      rw [List.cons_append, List.cons_append]
      refine .blank (ih (pos + 1) dest last l o o' post1 htail hopt hrt ?_ ?_ ?_ ?_ hfol)
      · rw [frame_single1_cons] at hnd; exact hnd.tail
      · intro q op hm; exact hpre_nsr q op (by rw [frame_single1_cons]; exact List.mem_cons_of_mem _ hm)
      · rw [frame_single1_cons] at hpre_err; exact hpre_err
      · intro q op hm; exact hno0 q op (by rw [frame_single1_cons]; exact List.mem_cons_of_mem _ hm)
  | @wrote o1 o1' rest rest' hopt1 hnrt1 hw1 hlen1 h01 h11 _ ih =>
    intro pos dest last pre1 o o' post1 heq hopt hrt hnd hpre_nsr hpre_err hno0 hfol
    have hopt1' : RouterAccept.IsOption o1' :=
      ⟨by have := hopt1.1; omega, (by rw [h11, hlen1, hopt1.2.1]), (by rw [h01]; exact hopt1.2.2)⟩
    cases pre1 with
    | nil =>
      exfalso; apply hnrt1; simp only [List.nil_append] at heq
      have ha := byte_append_left o1' rest' 0 (by have := hopt1'.1; omega)
      have hb := byte_append_left o post1 0 (by have := hopt.1; omega)
      rw [heq] at ha; unfold RouterAccept.IsRoute at hrt ⊢; omega
    | cons a l =>
      have hlen_le : o1'.length ≤ (a :: l).length := by
        have hfr_pre : OptionsFramed (a :: l) := (optionsFramed_iff_frame_error_none (a :: l) pos).mpr hpre_err
        have hb0_eq : a.val = RouterAccept.byte o1' 0 := by
          match o1' with
          | [] => have := hopt1'.1; simp at this
          | x :: xs => simp only [List.cons_append, List.cons.injEq] at heq; rw [heq.1]; rfl
        have ha0 : a.val ≠ 0 := by have := hopt1'.2.2; omega
        have ha1 : a.val ≠ 1 := by have := hopt1'.2.2; omega
        unfold OptionsFramed at hfr_pre; simp only [ha0, ha1, ↓reduceIte] at hfr_pre
        match l with
        | [] => exact False.elim hfr_pre
        | len :: tl =>
          obtain ⟨_, hfit_l, _⟩ := hfr_pre
          have hlen_eq : len.val = o1'.length := by
            match o1' with
            | [] => have := hopt1'.1; simp at this
            | [_] => have := hopt1'.1; simp at this
            | x :: y :: ys =>
              simp only [List.cons_append, List.cons.injEq] at heq
              have hb1 : y.val = (x :: y :: ys).length := hopt1'.2.1
              rw [← heq.2.1]; exact hb1
          simp only [List.length_cons]; omega
      have hsplit_pre : a :: l = o1' ++ (a :: l).drop o1'.length := by
        have ht : (a :: l).take o1'.length = o1' := by
          have := congrArg (List.take o1'.length) heq
          rw [List.append_assoc, List.take_append_of_le_length hlen_le,
            List.take_append_of_le_length (Nat.le_refl _), List.take_length] at this
          exact this.symm
        conv_lhs => rw [← List.take_append_drop o1'.length (a :: l), ht]
      set l' := (a :: l).drop o1'.length
      have htail : rest' = l' ++ o ++ post1 := by
        rw [hsplit_pre, List.append_assoc, List.append_assoc] at heq
        exact (List.append_cancel_left heq).trans (List.append_assoc l' o post1).symm
      rw [hsplit_pre, List.append_assoc, List.append_assoc, ← List.append_assoc l' o' post1]
      refine .wrote hopt1 hnrt1 (fun h => by cases h) hw1
        (ih (pos + o1'.length) dest last l' o o' post1 htail hopt hrt ?_ ?_ ?_ ?_ hfol)
      · rw [frame_isOption_cons pos o1' rest' hopt1'] at hnd; exact hnd.tail
      · intro q op hm; rw [hsplit_pre, frame_isOption_cons pos o1' l' hopt1'] at hpre_nsr
        exact hpre_nsr q op (List.mem_cons_of_mem _ hm)
      · rw [hsplit_pre, frame_isOption_cons pos o1' l' hopt1'] at hpre_err; exact hpre_err
      · intro q op hm; rw [hsplit_pre, frame_isOption_cons pos o1' l' hopt1'] at hno0
        exact hno0 q op (List.mem_cons_of_mem _ hm)
  | @route o1 rest rest' hopt1 hrt1 hmore _ =>
    intro pos dest last pre1 o o' post1 heq hopt hrt hnd hpre_nsr hpre_err _ hfol
    cases pre1 with
    | nil =>
      simp only [List.nil_append] at heq ⊢
      have hlen_eq : o1.length = o.length := by
        have h1 := byte_append_left o1 rest' 1 (by have := hopt1.1; omega)
        have h2 := byte_append_left o post1 1 (by have := hopt.1; omega)
        rw [heq] at h1; have := hopt1.2.1; have := hopt.2.1; omega
      obtain ⟨rfl, rfl⟩ := List.append_inj heq hlen_eq
      rw [frame_isOption_cons pos o1 rest' hopt1] at hnd
      have hsr1 : (decodeIpv4Option (.tlv (RouterAccept.byte o1 0) o1.length (RouterAccept.spec (o1.drop 2)))).isSourceRoute = true := by
        unfold RouterAccept.IsRoute at hrt1
        rcases hrt1 with h | h
        · simp [h, decodeIpv4Option, Ipv4Option.isSourceRoute]
        · simp [h, decodeIpv4Option, Ipv4Option.isSourceRoute]
      exact .route hopt1 hrt1 hfol (recordRel_to_options_no_route hmore (pos + o1.length) last (hnd.no_later_route hsr1))
    | cons a l =>
      exfalso
      have hfr_pre : OptionsFramed (a :: l) := (optionsFramed_iff_frame_error_none (a :: l) pos).mpr hpre_err
      have hb0_eq : a.val = RouterAccept.byte o1 0 := by
        match o1 with
        | [] => have := hopt1.1; simp at this
        | x :: xs => simp only [List.cons_append, List.cons.injEq] at heq; rw [heq.1]; rfl
      have hrt_a : a.val = 131 ∨ a.val = 137 := by rw [hb0_eq]; exact hrt1
      unfold OptionsFramed at hfr_pre; simp only [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, ↓reduceIte] at hfr_pre
      match l with
      | [] => exact False.elim hfr_pre
      | len :: tl =>
        obtain ⟨h2, hfit, _⟩ := hfr_pre
        have h0' : (⟨a.bv⟩ : UInt8).toNat ≠ 0 := by change a.val ≠ 0; omega
        have h1' : (⟨a.bv⟩ : UInt8).toNat ≠ 1 := by change a.val ≠ 1; omega
        have hl' : (⟨len.bv⟩ : UInt8).toNat = len.val := rfl
        have hmem : (pos, .tlv a.val len.val ((RouterAccept.spec tl).take (len.val - 2))) ∈
            (frameIpv4Options pos (RouterAccept.spec (a :: len :: tl))).items := by
          simp only [RouterAccept.spec, List.map_cons, frameIpv4Options, h0', h1', hl', List.length_map,
            show ¬ (len.val < 2 ∨ len.val - 2 > tl.length) by omega, ↓reduceIte, List.mem_cons]; left; rfl
        have hfalse := hpre_nsr pos _ hmem
        rcases hrt_a with h131 | h137
        · simp [h131, decodeIpv4Option, Ipv4Option.isSourceRoute] at hfalse
        · simp [h137, decodeIpv4Option, Ipv4Option.isSourceRoute] at hfalse

/-- Running `options.follow_route` on `header1` after a `RecordRel` yields
`RouterAccept.Options (some w) false`. -/
theorem follow_route_after_record_spec {D : Type} {w : RouterAccept.Writer}
    {ports : Slice (interface.Port D)} {orig : rules.Origin}
    (hOwns : OwnsV4Spec ports orig w.mine) (header1 : Slice U8) (me : Array U8 4#usize) (opts0 : RouterAccept.Octets)
    (hme : w.me me.val) (hsr : RouterProofs.Effect.Options.SourceRoutesOk header1)
    (hrel : RecordRel w opts0 (header1.val.drop 20)) (hnd0 : NoDupOnce opts0) :
    options.follow_route header1 ports orig me ⦃ header2 =>
      header2.length = header1.length ∧ header2.val.take 16 = header1.val.take 16 ∧
      RouterAccept.Options (some w) false (RouterAccept.part header1.val 16 4) opts0
        (RouterAccept.part header2.val 16 4) (header2.val.drop 20) ⦄ := by
  have hlen1_val : header1.val.length = header1.length := rfl
  have hfr1 : OptionsFramed (header1.val.drop 20) := sourceRoutesOkFrom_to_optionsFramed header1 20 hsr.2.2
  have hnd1 : NoDupOnceItems (frameIpv4Options 20 (RouterAccept.spec (header1.val.drop 20))).items :=
    recordRel_preserves_noDupOnce hrel 20 hnd0
  obtain ⟨o, hro_eq, ho⟩ := Library.ok_of_spec
    (route_of_loop_framed_spec header1 20#usize hsr.2.1 (by have := hsr.1; scalar_tac) hfr1)
  have hvalid := RouterProofs.Effect.Options.route_of_valid header1 hsr
  have hro_eq' : options.route_of header1 = ok o := hro_eq
  rw [hro_eq', WP.spec_ok] at hvalid
  unfold options.follow_route; rw [hro_eq', bind_ok]
  cases o with
  | none =>
    simp only [WP.spec_ok]
    exact ⟨trivial, trivial, recordRel_to_options_no_route hrel 20 (RouterAccept.part header1.val 16 4) ho⟩
  | some pos =>
    obtain ⟨hp20, hp1, h2sz, hfit, hkp, pre, post, _, hpre_fr, hpre_nsr, hpre_no0⟩ := ho
    obtain ⟨_, _, _, hopt_ok⟩ := hvalid
    apply WP.spec_mono (follow_route_loop_semantic hOwns header1 me pos hme hsr.1 hsr.2.1 hp20 hp1 hfit hopt_ok)
    intro header2 ⟨hlen2, ht16, hpre2, hpost2, hsz2, hfol⟩
    refine ⟨hlen2, ht16, ?_⟩
    set pre1 := (header1.val.drop 20).take (pos.val - 20)
    set o1 := optAt header1.val pos.val
    set o2 := optAt header2.val pos.val
    set post1 := header1.val.drop (pos.val + header1.val[pos.val + 1]!.val)
    have hsplit1 : header1.val.drop 20 = pre1 ++ o1 ++ post1 := drop20_split header1.val pos.val _ hp20
    have hsplit2 : header2.val.drop 20 = pre1 ++ o2 ++ post1 := by
      rw [← hpre2, ← hpost2]; dsimp only [o2, optAt]; rw [hsz2]; exact drop20_split header2.val pos.val _ hp20
    have ho1_len : o1.length = header1.val[pos.val + 1]!.val := by
      simp only [o1, optAt, List.length_take, List.length_drop, hlen1_val]; omega
    have ho1_b0 : RouterAccept.byte o1 0 = header1.val[pos.val]!.val := by
      rw [optByte_eq_getElem! o1 0 (by omega), List.getElem!_eq_getElem?_getD,
        show o1[0]? = header1.val[pos.val]? by dsimp only [o1, optAt]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero],
        ← List.getElem!_eq_getElem?_getD]
    have ho1_b1 : RouterAccept.byte o1 1 = o1.length := by
      rw [optByte_eq_getElem! o1 1 (by omega), List.getElem!_eq_getElem?_getD,
        show o1[1]? = header1.val[pos.val + 1]? by dsimp only [o1, optAt]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop],
        ← List.getElem!_eq_getElem?_getD, ho1_len]
    have ho1_opt : RouterAccept.IsOption o1 := ⟨by omega, ho1_b1, by omega⟩
    have ho1_rt : RouterAccept.IsRoute o1 := by unfold RouterAccept.IsRoute; omega
    have hpre_fr' : frameIpv4Options 20 (RouterAccept.spec pre1) =
        { items := pre, padStart := pos.val, padding := [], error := none } := hpre_fr
    rw [hsplit2]
    exact recordRel_to_options_one_route hrel 20 (RouterAccept.part header1.val 16 4)
      (RouterAccept.part header2.val 16 4) pre1 o1 o2 post1 hsplit1 ho1_opt ho1_rt hnd1
      (by rw [hpre_fr']; exact hpre_nsr) (by rw [hpre_fr']) (by rw [hpre_fr']; exact hpre_no0) hfol

/-- Composing `options.record` and `options.follow_route` produces
`RouterAccept.Options (some w) false`. -/
theorem record_follow_route_spec {D : Type} {w : RouterAccept.Writer}
    {ports : Slice (interface.Port D)} {orig : rules.Origin}
    (hOwns : OwnsV4Spec ports orig w.mine) (header : Slice U8) (me : Array U8 4#usize) (clock : U32)
    (hme : w.me me.val) (hclk : w.clock = (core.num.U32.to_be_bytes clock).val)
    (hok : RouterProofs.Effect.Options.OptionsOk header) (hnd : NoDupOnce (header.val.drop 20)) :
    (do let h1 ← options.record header ports orig me clock
        options.follow_route h1 ports orig me) ⦃ header2 =>
      header2.length = header.length ∧ header2.val.take 16 = header.val.take 16 ∧
      RouterAccept.Options (some w) false (RouterAccept.part header.val 16 4) (header.val.drop 20)
        (RouterAccept.part header2.val 16 4) (header2.val.drop 20) ⦄ := by
  step with record_semantic hOwns header me clock hme hclk hok as ⟨h1, hlen1, ht20, hsr1, hrel1⟩
  apply WP.spec_mono (follow_route_after_record_spec hOwns h1 me (header.val.drop 20) hme hsr1 hrel1 hnd)
  intro h2 ⟨hlen2, ht16_2, hopts2⟩
  have ht16_1 : h1.val.take 16 = header.val.take 16 := by
    have := congrArg (List.take 16) ht20
    rwa [List.take_take, Nat.min_eq_left (by decide), List.take_take, Nat.min_eq_left (by decide)] at this
  have hp16_1 : RouterAccept.part h1.val 16 4 = RouterAccept.part header.val 16 4 := by
    unfold RouterAccept.part
    have := congrArg (List.drop 16) ht20
    rwa [List.drop_take, List.drop_take] at this
  exact ⟨hlen2.trans hlen1, ht16_2.trans ht16_1, by rwa [hp16_1] at hopts2⟩

/-- Retargets an `Options` derivation that used arbitrary 4-octet `me` values
to a real `Writer` `w` (leaving non-route options unchanged via `Wrote.stays`). -/
theorem options_retarget_me {w : RouterAccept.Writer} {dest opts last after : RouterAccept.Octets}
    (ho : RouterAccept.Options (some ⟨w.mine, fun me => me.length = 4, w.clock⟩) false dest opts last after)
    (hself : ∀ d, w.mine d → d.length = 4 → w.me d) :
    dest.length = 4 → opts.length ≤ 40 →
      ∃ after', RouterAccept.Options (some w) false dest opts last after' := by
  induction ho with
  | none dest => intro _ _; exact ⟨[], .none dest⟩
  | ended dest rest => intro _ _; exact ⟨0#u8 :: rest, .ended dest rest⟩
  | blank _ ih =>
    intro hd4 h40; obtain ⟨r', hr'⟩ := ih hd4 (by simp at h40; omega)
    exact ⟨1#u8 :: r', .blank hr'⟩
  | dropped _ hnc => cases hnc.1
  | @wrote _ _ o _ rest _ opt nrt _ _ _ ih =>
    intro hd4 h40; obtain ⟨r', hr'⟩ := ih hd4 (by simp at h40; omega)
    exact ⟨o ++ r', .wrote opt nrt (fun h => by cases h) (.stays (some w) o) hr'⟩
  | @route _ next _ o _ rest _ opt rt fol _ ih =>
    intro hd4 h40
    obtain ⟨o', fol'⟩ := follows_retarget_me fol hself o rfl (by simp at h40; omega) rfl rfl hd4
    obtain ⟨r', hr'⟩ := ih (follows_dest_len fol hd4) (by simp at h40; omega)
    exact ⟨o' ++ r', .route opt rt fol' hr'⟩

/-- Any framed options area with no source route satisfies `Options (some w) false`
reflexively (via `Wrote.stays`). -/
theorem options_refl_of_no_route (w : RouterAccept.Writer) (dest opts : RouterAccept.Octets)
    (hfr : OptionsFramed opts)
    (hnsr : ∀ q op, (q, op) ∈ (frameIpv4Options 20 (RouterAccept.spec opts)).items →
      (decodeIpv4Option op).isSourceRoute = false) :
    RouterAccept.Options (some w) false dest opts dest opts :=
  recordRel_to_options_no_route (recordRel_refl w opts hfr) 20 dest hnsr

/-- Any framed options area satisfies `Options (some w) false` reflexively when no
4-octet destination belongs to `w.mine`. -/
theorem options_refl_of_not_mine {w : RouterAccept.Writer} (hnm : ∀ d, d.length = 4 → ¬ w.mine d)
    {dest opts : RouterAccept.Octets} (hd4 : dest.length = 4) (hfr : OptionsFramed opts) :
    RouterAccept.Options (some w) false dest opts dest opts := by
  generalize hk : opts.length = k
  induction k using Nat.strong_induction_on generalizing opts with
  | _ k ih =>
    subst hk
    match opts with
    | [] => exact .none dest
    | b :: rest =>
      unfold OptionsFramed at hfr
      by_cases h0 : b.val = 0
      · rw [show b = 0#u8 from UScalar.eq_of_val_eq h0]; exact .ended dest rest
      · simp only [h0, ↓reduceIte] at hfr
        by_cases h1 : b.val = 1
        · simp only [h1, ↓reduceIte] at hfr
          rw [show b = 1#u8 from UScalar.eq_of_val_eq h1]; exact .blank (ih rest.length (by simp) hfr rfl)
        · simp only [h1, ↓reduceIte] at hfr
          match rest with
          | [] => exact False.elim hfr
          | len :: tail =>
            obtain ⟨h2, hfit, hrest⟩ := hfr
            let o : RouterAccept.Octets := b :: len :: tail.take (len.val - 2)
            let rem : RouterAccept.Octets := tail.drop (len.val - 2)
            have hsplit : b :: len :: tail = o ++ rem := by simp only [o, rem, List.cons_append, List.take_append_drop]
            have hol : o.length = len.val := by simp [o]; omega
            have hIsOpt : RouterAccept.IsOption o := ⟨by omega, (by rw [hol]; rfl), show 2 ≤ b.val by omega⟩
            have hmore := ih rem.length (by simp [rem]; omega) hrest rfl
            rw [hsplit]
            by_cases hrt : RouterAccept.IsRoute o
            · exact .route hIsOpt hrt
                (.ends (fun w' hw' hm => by cases hw'; exact absurd hm (hnm dest hd4))) hmore
            · exact .wrote hIsOpt hrt (fun h => by cases h) (.stays (some w) o) hmore

end RouterProofs.Contained.Packets

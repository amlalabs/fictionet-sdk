import DhcpEngine.Lemmas.Client.Stage.Recv.Offer

/-! # Reading a DHCPACK's configuration changes only the scratch arena

The *_spec, from an `ok` result, of the parts of `Client.input` that read a
DHCPACK's configuration: `parameter_in`, `cover` and `covered_codes`
(the scratch slice keeps its length), `Client.locate`,
`Client.vendor_recognized`, `Client.mask` and `Client.configure` (only the
scratch arena changes, and it can still hold any option of the message:
`Indexed`), and `Client.vendor_notices` (at most one notice queued). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes ScratchLawful)

namespace DhcpClientRecv

open DhcpClientView

section Conf

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A scratch slice that can hold any option of the payload `sl` that the
index `idx` was built from. -/
structure RoomFor (m : Received B) (sl : Slice U8) (idx : dhcp.Index) (sc : Slice U8) : Prop where
  as_ref : asRef.as_ref m.payload = ok sl
  decode : dhcp.decode sl = ok (.Ok m.reading)
  build : ∃ idx0, dhcp.Index.build idx0 sl m.reading.overload = ok idx
  room : sl.val.length ≤ sc.val.length

theorem RoomFor.of_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc sc' : Slice U8}
    (h : RoomFor asRef m sl idx sc) (hl : sc'.val.length = sc.val.length) :
    RoomFor asRef m sl idx sc' :=
  ⟨h.as_ref, h.decode, h.build, by rw [hl]; exact h.room⟩

/-- `dhcp.locate` on the index of the payload keeps the scratch slice's
length. -/
theorem locate_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc : Slice U8}
    (h : RoomFor asRef m sl idx sc) (code : U8) {l : dhcp.Located} {sc' : Slice U8}
    (hl : dhcp.locate sl m.reading.overload idx code sc = ok (l, sc')) :
    sc'.val.length = sc.val.length := by
  obtain ⟨idx0, hidx⟩ := h.build
  obtain ⟨-, -, -, ⟨h240, hmax⟩⟩ := DhcpRfc.accepted sl m.reading h.decode
  obtain ⟨idx2, hb2, hix2⟩ := DhcpIndex.build_spec idx0 sl m.reading.overload h240 hmax
  rw [hidx, Result.ok.injEq] at hb2
  subst hb2
  obtain ⟨r2, out2, hlo2, ⟨hlen2, -⟩⟩ :=
    DhcpIndex.locate_spec sl m.reading.overload idx code sc h240 h.room hix2
  have hu := ok_unique hl hlo2
  rw [Prod.mk.injEq] at hu
  rw [hu.2]
  exact hlen2

/-- `parameter_in` keeps the scratch slice's length. -/
theorem parameter_in_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc : Slice U8}
    (h : RoomFor asRef m sl idx sc) (code : U8) {b : Bool} {sc' : Slice U8}
    (hp : parameter_in asRef idx sc m code = ok (b, sc')) :
    sc'.val.length = sc.val.length := by
  unfold parameter_in at hp
  obtain ⟨b1, -, hp⟩ := bind_eq_ok _ _ _ hp
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hp
    rw [← hp.2]
  | true =>
    simp only [↓reduceIte] at hp
    obtain ⟨b2, -, hp⟩ := bind_eq_ok _ _ _ hp
    cases b2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hp
      rw [← hp.2]
    | true =>
      simp only [↓reduceIte] at hp
      obtain ⟨bytes, hbytes, hp⟩ := bind_eq_ok _ _ _ hp
      rw [h.as_ref, Result.ok.injEq] at hbytes
      subst hbytes
      obtain ⟨⟨l, sc1⟩, hl, hp⟩ := bind_eq_ok _ _ _ hp
      have hlen := locate_len asRef h code hl
      rw [uncurry_apply_pair] at hp
      cases l with
      | Absent =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at hp
        rw [← hp.2, hlen]
      | NoRoom =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at hp
        rw [← hp.2, hlen]
      | At pos n =>
        dsimp only at hp
        obtain ⟨i, -, hp⟩ := bind_eq_ok _ _ _ hp
        obtain ⟨s, -, hp⟩ := bind_eq_ok _ _ _ hp
        obtain ⟨b3, -, hp⟩ := bind_eq_ok _ _ _ hp
        simp only [Result.ok.injEq, Prod.mk.injEq] at hp
        rw [← hp.2, hlen]
      | Held n =>
        dsimp only at hp
        obtain ⟨s, -, hp⟩ := bind_eq_ok _ _ _ hp
        obtain ⟨b3, -, hp⟩ := bind_eq_ok _ _ _ hp
        simp only [Result.ok.injEq, Prod.mk.injEq] at hp
        rw [← hp.2, hlen]

/-- `cover` keeps the scratch slice's length. -/
theorem cover_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc : Slice U8}
    (h : RoomFor asRef m sl idx sc) (covered : Codes) (vendor : Bool) (code : U8)
    {covered' : Codes} {sc' : Slice U8}
    (hc : cover asRef covered idx sc m vendor code = ok (covered', sc')) :
    sc'.val.length = sc.val.length := by
  unfold cover at hc
  obtain ⟨b, -, hc⟩ := bind_eq_ok _ _ _ hc
  split at hc
  · obtain ⟨⟨b1, sc1⟩, hp, hc⟩ := bind_eq_ok _ _ _ hc
    have hlen := parameter_in_len asRef h code hp
    rw [uncurry_apply_pair] at hc
    cases b1 with
    | true =>
      simp only [↓reduceIte] at hc
      obtain ⟨c1, -, hc⟩ := bind_eq_ok _ _ _ hc
      simp only [Result.ok.injEq, Prod.mk.injEq] at hc
      rw [← hc.2, hlen]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hc
      rw [← hc.2, hlen]
  · simp only [Result.ok.injEq, Prod.mk.injEq] at hc
    rw [← hc.2]

theorem covered_codes_loop0_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index}
    (explicit : Slice Parameter) (vendor : Bool) :
    ∀ n (sc sc' : Slice U8) (covered covered' : Codes) (i : Usize),
      explicit.val.length - i.val = n → RoomFor asRef m sl idx sc →
      covered_codes_loop0 asRef explicit idx sc m vendor covered i = ok (sc', covered') →
      sc'.val.length = sc.val.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro sc sc' covered covered' i hn h hl
    rw [covered_codes_loop0] at hl
    by_cases hlt : i < Slice.len explicit
    · have hilt : i.val < explicit.val.length := by
        have := (UScalar.lt_equiv _ _).1 hlt; simpa using this
      simp only [hlt, ↓reduceIte] at hl
      obtain ⟨p, -, hl⟩ := bind_eq_ok _ _ _ hl
      obtain ⟨⟨c1, sc1⟩, hc, hl⟩ := bind_eq_ok _ _ _ hl
      rw [uncurry_apply_pair] at hl
      have hlen := cover_len asRef h covered vendor p.code hc
      obtain ⟨i2, hi2, hl⟩ := bind_eq_ok _ _ _ hl
      obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hij := ok_unique hi2 hj
      subst hij
      have h1 : (1#usize).val = 1 := rfl
      rw [← hlen]
      exact ih _ (by omega) sc1 sc' c1 covered' i2 rfl (h.of_len asRef hlen) hl
    · simp only [hlt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hl
      rw [← hl.1]

theorem covered_codes_loop1_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index}
    (host : Codes) (vendor : Bool) :
    ∀ n (sc sc' : Slice U8) (covered covered' : Codes) (j : Usize),
      CATALOG.val.length - j.val = n → RoomFor asRef m sl idx sc →
      covered_codes_loop1 asRef host idx sc m vendor covered j = ok (covered', sc') →
      sc'.val.length = sc.val.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro sc sc' covered covered' j hn h hl
    rw [covered_codes_loop1] at hl
    obtain ⟨s, hs, hl⟩ := bind_eq_ok _ _ _ hl
    have hs' : s = Array.to_slice CATALOG := by
      simp only [lift, Result.ok.injEq] at hs; exact hs.symm
    subst hs'
    by_cases hlt : j < Slice.len (Array.to_slice CATALOG)
    · have hjlt : j.val < CATALOG.val.length := by
        have := (UScalar.lt_equiv _ _).1 hlt; simpa [Array.to_slice] using this
      simp only [hlt, ↓reduceIte] at hl
      obtain ⟨code, -, hl⟩ := bind_eq_ok _ _ _ hl
      obtain ⟨b, -, hl⟩ := bind_eq_ok _ _ _ hl
      obtain ⟨⟨sc1, c1⟩, hcv, hl⟩ := bind_eq_ok _ _ _ hl
      rw [uncurry_apply_pair] at hl
      have hlen : sc1.val.length = sc.val.length := by
        cases b with
        | true =>
          simp only [↓reduceIte] at hcv
          obtain ⟨⟨c2, sc2⟩, hc, hcv⟩ := bind_eq_ok _ _ _ hcv
          rw [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at hcv
          rw [← hcv.1]
          exact cover_len asRef h covered vendor code hc
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hcv
          rw [← hcv.1]
      obtain ⟨j1, hj1, hl⟩ := bind_eq_ok _ _ _ hl
      obtain ⟨k, hk, hkv⟩ := Library.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize)
        (by scalar_tac))
      have hjk := ok_unique hj1 hk
      subst hjk
      have h1 : (1#usize).val = 1 := rfl
      rw [← hlen]
      exact ih _ (by omega) sc1 sc' c1 covered' j1 rfl (h.of_len asRef hlen) hl
    · simp only [hlt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hl
      rw [← hl.2]

/-- `covered_codes` keeps the scratch slice's length. -/
theorem covered_codes_len {m : Received B} {sl : Slice U8} {idx : dhcp.Index} {sc : Slice U8}
    (h : RoomFor asRef m sl idx sc) (explicit : Slice Parameter) (host : Codes) (vendor : Bool)
    {covered : Codes} {sc' : Slice U8}
    (hc : covered_codes asRef explicit host idx sc m vendor = ok (covered, sc')) :
    sc'.val.length = sc.val.length := by
  unfold covered_codes at hc
  obtain ⟨⟨sc1, c1⟩, h0, hc⟩ := bind_eq_ok _ _ _ hc
  rw [uncurry_apply_pair] at hc
  have h1 := covered_codes_loop0_len asRef explicit vendor _ sc sc1 Codes.NONE c1 0#usize rfl h h0
  rw [← h1]
  exact covered_codes_loop1_len asRef host vendor _ sc1 sc' c1 covered 0#usize rfl
    (h.of_len asRef h1) hc

/-- `Client.locate` changes only the scratch arena, which stays indexed. -/
theorem locate_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {code : U8}
    {l : dhcp.Located} (hl : Client.locate asRef cl inst c m code = ok (l, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  obtain ⟨l', scr, -, ⟨hl', -, hix, -⟩⟩ := locate_spec' asRef cl inst hlaw h code
  have hu := ok_unique hl hl'
  rw [Prod.mk.injEq] at hu
  exact ⟨scr, hu.2, hix⟩

/-- `Client.word` changes only the scratch arena, which stays indexed. -/
theorem word_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {code : U8}
    {r : Option U32} (hw : Client.word asRef cl inst c m code = ok (r, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  obtain ⟨r', scr, hw', ⟨hix, -⟩⟩ := word_spec asRef cl inst hlaw h code
  have hu := ok_unique hw hw'
  rw [Prod.mk.injEq] at hu
  exact ⟨scr, hu.2, hix⟩

/-- `Client.vendor_recognized` changes only the scratch arena. -/
theorem vendor_recognized_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {b : Bool}
    (hv : Client.vendor_recognized asRef cl inst c m = ok (b, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  unfold Client.vendor_recognized at hv
  obtain ⟨⟨l, c1⟩, hl, hv⟩ := bind_eq_ok _ _ _ hv
  rw [uncurry_apply_pair] at hv
  obtain ⟨scr, rfl, hix⟩ := locate_frame asRef cl inst hlaw h hl
  obtain ⟨vals, -, hv⟩ := bind_eq_ok _ _ _ hv
  obtain ⟨vendors, -, hv⟩ := bind_eq_ok _ _ _ hv
  refine ⟨scr, ?_, hix⟩
  cases l with
  | Absent | NoRoom =>
    dsimp only at hv
    split at hv
    · simp only [Result.ok.injEq, Prod.mk.injEq] at hv; exact hv.2.symm
    · obtain ⟨s, -, hv⟩ := bind_eq_ok _ _ _ hv
      obtain ⟨b1, -, hv⟩ := bind_eq_ok _ _ _ hv
      simp only [Result.ok.injEq, Prod.mk.injEq] at hv; exact hv.2.symm
  | At pos n =>
    dsimp only at hv
    obtain ⟨s, -, hv⟩ := bind_eq_ok _ _ _ hv
    obtain ⟨i, -, hv⟩ := bind_eq_ok _ _ _ hv
    obtain ⟨s1, -, hv⟩ := bind_eq_ok _ _ _ hv
    obtain ⟨b1, -, hv⟩ := bind_eq_ok _ _ _ hv
    simp only [Result.ok.injEq, Prod.mk.injEq] at hv; exact hv.2.symm
  | Held n =>
    dsimp only at hv
    obtain ⟨s, -, hv⟩ := bind_eq_ok _ _ _ hv
    obtain ⟨s1, -, hv⟩ := bind_eq_ok _ _ _ hv
    obtain ⟨b1, -, hv⟩ := bind_eq_ok _ _ _ hv
    simp only [Result.ok.injEq, Prod.mk.injEq] at hv; exact hv.2.symm

/-- `Client.mask` changes only the scratch arena. -/
theorem mask_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {r : Option U32}
    (hm : Client.mask asRef cl inst c m = ok (r, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  unfold Client.mask at hm
  obtain ⟨⟨b, c1⟩, hp, hm⟩ := bind_eq_ok _ _ _ hm
  rw [uncurry_apply_pair] at hm
  obtain ⟨scr, rfl, hix⟩ := parameter_frame asRef cl inst hlaw h hp
  cases b with
  | true =>
    simp only [↓reduceIte] at hm
    obtain ⟨scr2, rfl, hix2⟩ := word_frame asRef cl inst hlaw hix hm
    exact ⟨scr2, rfl, hix2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hm
    exact ⟨scr, hm.2.symm, hix⟩

/-- `Client.configure` changes only the scratch arena, which stays indexed. -/
theorem configure_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {address : U32} {conf : Configuration B}
    (hc : Client.configure asRef cl inst c m address = ok (conf, c')) {sl : Slice U8}
    (h : Indexed asRef inst c m sl) :
    conf.address = address ∧
      ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  unfold Client.configure at hc
  obtain ⟨⟨vendor, c1⟩, hv, hc⟩ := bind_eq_ok _ _ _ hc
  rw [uncurry_apply_pair] at hc
  obtain ⟨scr1, rfl, hix1⟩ := vendor_recognized_frame asRef cl inst hlaw h hv
  obtain ⟨defs, -, hc⟩ := bind_eq_ok _ _ _ hc
  obtain ⟨⟨s1, back⟩, hmut, hc⟩ := bind_eq_ok _ _ _ hc
  rw [uncurry_apply_pair] at hc
  obtain ⟨sc, back', href, ⟨hmut', hback⟩⟩ := hlaw (withScratch c scr1).arenas.scratch
  have hu := ok_unique hmut hmut'
  rw [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  obtain ⟨⟨covered, s2⟩, hcov, hc⟩ := bind_eq_ok _ _ _ hc
  rw [uncurry_apply_pair] at hc
  have hroom : RoomFor asRef m sl (withScratch c scr1).index s1 := by
    obtain ⟨idx0, hidx⟩ := hix1.build
    exact ⟨hix1.as_ref, hix1.decode, ⟨idx0, hidx⟩, hix1.room asRef inst s1 href⟩
  have hlen := covered_codes_len asRef hroom _ _ _ hcov
  have hs2 := hback s2 (by simp [Slice.length, hlen])
  have hix2 : Indexed asRef inst (withScratch c (back s2)) m sl :=
    (h.with_scratch asRef inst (back s2) s2 hs2 (by rw [hlen]; exact hix1.scratch s1 href))
  obtain ⟨⟨b, c3⟩, hp, hc⟩ := bind_eq_ok _ _ _ hc
  rw [uncurry_apply_pair] at hc
  obtain ⟨scr3, rfl, hix3⟩ := parameter_frame asRef cl inst hlaw hix2 hp
  obtain ⟨⟨c4, bc⟩, hb, hc⟩ := bind_eq_ok _ _ _ hc
  rw [uncurry_apply_pair] at hc
  have hc4 : ∃ scr, c4 = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
    cases b with
    | true =>
      simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hb
      exact ⟨scr3, hb.1.symm, hix3⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      split at hb
      · simp only [Result.ok.injEq, Prod.mk.injEq] at hb
        exact ⟨scr3, hb.1.symm, hix3⟩
      · obtain ⟨⟨o, c5⟩, hmk, hb⟩ := bind_eq_ok _ _ _ hb
        rw [uncurry_apply_pair] at hb
        obtain ⟨scr5, rfl, hix5⟩ := mask_frame asRef cl inst hlaw hix3 hmk
        obtain ⟨o1, -, hb⟩ := bind_eq_ok _ _ _ hb
        simp only [Result.ok.injEq, Prod.mk.injEq] at hb
        exact ⟨scr5, hb.1.symm, hix5⟩
  obtain ⟨scr4, rfl, hix4⟩ := hc4
  obtain ⟨r, -, hc⟩ := bind_eq_ok _ _ _ hc
  simp only [Result.ok.injEq, Prod.mk.injEq] at hc
  exact ⟨by rw [← hc.1], scr4, hc.2.symm, hix4⟩

end Conf

end DhcpClientRecv

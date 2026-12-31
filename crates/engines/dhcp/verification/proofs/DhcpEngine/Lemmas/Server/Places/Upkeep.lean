import Library
import DhcpEngine.Lemmas.Server.Places.Ops
import DhcpEngine.Effect.Server.Receive.NowS
import DhcpEngine.Effect.Server.Table.Active
import DhcpEngine.Effect.Server.Table.SameKey
import DhcpEngine.Effect.Server.Table.ProbationOver
import DhcpEngine.Effect.Server.Table.Replaced
import DhcpEngine.Effect.Server.Upkeep.FirstFree
import DhcpEngine.Effect.Server.Upkeep.HeldOffer
import DhcpEngine.Effect.Server.Upkeep.OwnOffer
import DhcpEngine.Effect.Server.Upkeep.Mark
import DhcpEngine.Effect.Server.Upkeep.MarkBinding
import DhcpEngine.Effect.Server.Upkeep.UnmarkLive
import DhcpEngine.Effect.Server.Upkeep.UnmarkRecorded
import DhcpEngine.Effect.Server.Upkeep.BuildPlaces
import DhcpEngine.Effect.Server.Upkeep.UnmarkEndedOffers
import DhcpEngine.Effect.Server.Upkeep.UnmarkExpired
import DhcpEngine.Effect.Server.Upkeep.UnmarkKeyOffers
import DhcpEngine.Effect.Server.Upkeep.UnmarkProbationOver
import DhcpEngine.Effect.Server.Upkeep.UnmarkReplaced

/-! # Upkeep invariant preservation and totality lemmas

Preservation of link closure `P`, row length, and live/recorded counters across
the `server::upkeep` helpers, proved purely from the exact effect lemmas in
`DhcpEngine.Effect.Server.Upkeep.*` and `DhcpEngine.Lemmas.Server.Places.Ops`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerView DhcpServerPlaces DhcpServerDrop
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-! ## `first_free`, `held_offer`, `own_offer`, and `mark` -/

/-- `first_free` returns whenever both heads of `pool` lie in the link-closed set `P`. -/
theorem first_free_total {P : Nat → Prop} (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (pool : Usize)
        (pl : Slice server.places.Place)
    (hv : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.places = ok pl)
    (hbound : ∀ j, P j → j < pl.val.length)
    (hhead0 : P (s.heads.val + 2 * pool.val))
    (hhead1 : P (s.heads.val + 2 * pool.val + 1))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ r, server.upkeep.State.first_free inst s pool = ok r := by
  obtain ⟨r, hr⟩ := take_total pl s.heads pool hbound hhead0 hhead1 hlinks
  exact ⟨r, (first_free_effect inst s pool r).2 (.taken hv hr)⟩

/-- `held_offer` returns whenever `len ≤ rows.length` and every key fits in 255 octets. -/
theorem held_offer_total (rows : Slice server.Offer) (len : Usize)
    (now_ms : U64) (pool : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∃ r, server.upkeep.held_offer rows len now_ms pool key = ok r := by
  obtain ⟨r, hloop⟩ := Loop.LoopFirst.exists_of_step
    (n := len) (Skip := HeldOfferSkip rows now_ms pool key)
    (Hit := HeldOfferHit rows now_ms pool key) (dflt := none) (start := 0#usize)
    (fun i _ hilt => by
      have hir : i.val < rows.val.length := by omega
      have hr := index_ok rows i hir
      set o := rows.val[i.val]'hir
      by_cases hcond : o.pool = pool ∧ now_ms < o.held_until_ms
      · have hmem : o ∈ rows.val.take len.val := by
          have hlt : i.val < (rows.val.take len.val).length := by simp; omega
          have hget : (rows.val.take len.val)[i.val]'hlt = o := by simp [o]
          rw [← hget]
          exact List.getElem_mem hlt
        have hsk := same_key_eq o.key key (hrows o hmem) hk
        by_cases hkeq : keyOf o.key = keyOf key
        · have hskt : server.table.same_key o.key key = ok true := by simpa [hkeq] using hsk
          exact Or.inr ⟨some (num o.address), .hit hr hcond.1 hcond.2 hskt⟩
        · have hskf : server.table.same_key o.key key = ok false := by simpa [hkeq] using hsk
          exact Or.inl (.other_key hr hcond.1 hcond.2 hskf)
      · exact Or.inl (.not_live_pool hr hcond))
  exact ⟨r, (held_offer_effect rows len now_ms pool key r).2 hloop⟩

/-- `own_offer` returns whenever `offers_len ≤ rows.length` and every key fits in 255 octets. -/
theorem own_offer_total (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) (rows : Slice server.Offer)
    (hv : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers = ok rows)
    (hlen : s.offers_len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take s.offers_len.val, o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∃ r, server.upkeep.State.own_offer inst s pool key = ok r := by
  obtain ⟨r, hr⟩ := held_offer_total rows s.offers_len s.now_ms pool key hlen hrows hk
  exact ⟨r, (own_offer_effect inst s pool key r).2 (.searched hv hr)⟩

/-- `upkeep::State::mark` only updates `s.places`. -/
theorem mark_frame (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (a : U32) (m : server.places.Mark)
    (h : server.upkeep.State.mark inst s config a m = ok s') :
    ∃ (pl pl' : Slice server.places.Place) (back : Slice server.places.Place → Pl),
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst.as_mut s.places = ok (pl, back) ∧
      server.places.mark pl config.pools s.heads a m = ok pl' ∧
      s' = { s with places := back pl' } := by
  match (mark_effect inst s config a m s').1 h with
  | .marked (pl := pl) (pl' := pl') (back := back) (view := hmut) (step := hm) =>
    exact ⟨pl, pl', back, hmut, hm, rfl⟩

/-- `upkeep::State::mark` writes back the marked places slice. -/
theorem mark_eq (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (a : U32) (m : server.places.Mark)
    (pl pl' : Slice server.places.Place) (back : Slice server.places.Place → Pl)
    (hmut : inst.coreconvertAsMutSelf_PlacesSlicePlaceInst.as_mut s.places = ok (pl, back))
    (hm : server.places.mark pl config.pools s.heads a m = ok pl') :
    server.upkeep.State.mark inst s config a m =
      ok { s with places := back pl' } :=
  (mark_effect inst s config a m _).2 (.marked hmut hm)

/-! ## `build_places` frame and invariant establishment -/

/-- `build_places` only updates `s.places`. -/
theorem build_places_frame (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (h : server.upkeep.State.build_places inst s config = ok s') :
    ∃ p', s' = { s with places := p' } := by
  match (build_places_effect inst s s' config).1 h with
  | .built .. => exact ⟨_, rfl⟩

private theorem build_binding_fold_exists (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (hpl : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
    (bindings : B) (sb : Slice server.Binding) (pools : Slice server.config.PoolRow)
    (len : Usize) (now_s : U64)
    (hsb : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref bindings = ok sb)
    (hlen : len.val ≤ sb.val.length)
    (p0 : Pl) (pl0 : Slice server.places.Place)
    (hpr0 : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p0 = ok pl0)
    (hsum : poolSum pools.val ≤ pl0.val.length)
    (hcnt0 : ∀ a f, server.places.find pools a = ok (some f) →
      ∀ (hr : f.row.val < pl0.val.length),
        (pl0.val[f.row.val]'hr).recorded.val =
          (sb.val.take 0).countP (fun b => decide (num b.address = a)) ∧
        (pl0.val[f.row.val]'hr).live.val =
          (sb.val.take 0).countP
            (fun b => decide (num b.address = a) && activeAt b now_s.val)) :
    ∃ p' pl',
      Loop.LoopFold len (BuildBindingStep inst bindings pools now_s) 0#usize p0 p' ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl0.val.length),
      (∀ j (hj : j < pl'.val.length),
        (pl'.val[j]'hj).prev = (pl0.val[j]'(by omega)).prev ∧
        (pl'.val[j]'hj).next = (pl0.val[j]'(by omega)).next) ∧
      (∀ a f, server.places.find pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').recorded.val =
            (sb.val.take len.val).countP (fun b => decide (num b.address = a)) ∧
          (pl'.val[f.row.val]'hr').live.val =
            (sb.val.take len.val).countP
              (fun b => decide (num b.address = a) && activeAt b now_s.val)) := by
  obtain ⟨p', hfold, pl', hpr', hl', hlk', hcnt'⟩ := Loop.LoopFold.exists_of_invariant
    (n := len) (Step := BuildBindingStep inst bindings pools now_s)
    (Inv := fun i p =>
      i.val ≤ len.val ∧
      ∃ pl, inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p = ok pl ∧
        ∃ (_hl : pl.val.length = pl0.val.length),
        (∀ j (hj : j < pl.val.length),
          (pl.val[j]'hj).prev = (pl0.val[j]'(by omega)).prev ∧
          (pl.val[j]'hj).next = (pl0.val[j]'(by omega)).next) ∧
        (∀ a f, server.places.find pools a = ok (some f) →
          ∀ (hr : f.row.val < pl.val.length),
            (pl.val[f.row.val]'hr).recorded.val =
              (sb.val.take i.val).countP (fun b => decide (num b.address = a)) ∧
            (pl.val[f.row.val]'hr).live.val =
              (sb.val.take i.val).countP
                (fun b => decide (num b.address = a) && activeAt b now_s.val)))
    (Post := fun p =>
      ∃ pl, inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p = ok pl ∧
        ∃ (_hl : pl.val.length = pl0.val.length),
        (∀ j (hj : j < pl.val.length),
          (pl.val[j]'hj).prev = (pl0.val[j]'(by omega)).prev ∧
          (pl.val[j]'hj).next = (pl0.val[j]'(by omega)).next) ∧
        (∀ a f, server.places.find pools a = ok (some f) →
          ∀ (hr' : f.row.val < pl.val.length),
            (pl.val[f.row.val]'hr').recorded.val =
              (sb.val.take len.val).countP (fun b => decide (num b.address = a)) ∧
            (pl.val[f.row.val]'hr').live.val =
              (sb.val.take len.val).countP
                (fun b => decide (num b.address = a) && activeAt b now_s.val)))
    (i := 0#usize) (s := p0)
    ⟨by simp, pl0, hpr0, rfl, fun _ _ => ⟨rfl, rfl⟩, hcnt0⟩
    (fun i i1 p hilt hi1 ⟨hle, pl, hpr, hclen, hclk, hcnt⟩ => by
      have hi1v : i1.val = i.val + 1 := by
        obtain ⟨z, hz, hzv⟩ := Loop.loopIndex_next i len hilt
        rw [hz] at hi1; cases Library.ok_inj hi1; exact hzv
      have hib : i.val < sb.val.length := by omega
      have hsb_le : sb.val.length ≤ Usize.max := sb.property
      have hr := index_ok sb i hib
      set b := sb.val[i.val]'hib
      have htake_succ : sb.val.take (i.val + 1) = sb.val.take i.val ++ [b] :=
        List.take_succ_eq_append_getElem hib
      obtain ⟨pl_ref, back1, href0, hmut1, hback1⟩ := hpl p
      rw [hpr] at href0; cases Library.ok_inj href0
      have hbump1 : ∀ f, server.places.find pools (num b.address) = ok (some f) →
          ∀ (hr' : f.row.val < pl.val.length), BumpOk (pl.val[f.row.val]'hr') .Recorded := by
        intro f hf hr'
        simp only [BumpOk]
        have h1 := (hcnt (num b.address) f hf hr').1
        have hcle := List.countP_le_length (l := sb.val.take i.val)
          (p := fun x => decide (num x.address = num b.address))
        have htl : (sb.val.take i.val).length = i.val := by simp; omega
        omega
      obtain ⟨pl1, hn1, hl1, hlk1, hc1⟩ :=
        note_spec pl pools (num b.address) .Recorded (by omega) hbump1
      have hpr1 := hback1 pl1 hl1
      have hact := active_eq b now_s
      cases ha : activeAt b now_s.val with
      | false =>
        rw [ha] at hact
        refine ⟨back1 pl1, .inactive hsb hr hmut1 hn1 hact rfl, by omega, pl1, hpr1,
          hl1.trans hclen, fun j hj => ?_, fun a f hf hr1 => ?_⟩
        · have l1 := hlk1 j hj
          have l0 := hclk j (by omega)
          exact ⟨l1.1.trans l0.1, l1.2.trans l0.2⟩
        · have h0 := hcnt a f hf (by omega)
          have c1 := hc1 a f hf hr1
          rw [hi1v, htake_succ, List.countP_append, List.countP_append]
          by_cases heq : a = num b.address
          · have c := c1.2 heq
            simp only [bumpLive, bumpRecorded] at c
            simp [heq, ha, c.1, c.2, h0.1, h0.2]
          · have c := c1.1 heq
            have hne' : num b.address ≠ a := Ne.symm heq
            simp [hne', ha, c.1, c.2, h0.1, h0.2]
      | true =>
        rw [ha] at hact
        obtain ⟨pl20, back2, href2, hmut2, hback2⟩ := hpl (back1 pl1)
        rw [hpr1] at href2; cases Library.ok_inj href2
        have hbump2 : ∀ f, server.places.find pools (num b.address) = ok (some f) →
            ∀ (hr' : f.row.val < pl1.val.length), BumpOk (pl1.val[f.row.val]'hr') .Live := by
          intro f hf hr'
          simp only [BumpOk]
          have h0 := (hcnt (num b.address) f hf (by omega)).2
          have c := (hc1 (num b.address) f hf hr').2 rfl
          simp only [bumpLive] at c
          have hcle := List.countP_le_length (l := sb.val.take i.val)
            (p := fun x => decide (num x.address = num b.address) && activeAt x now_s.val)
          have htl : (sb.val.take i.val).length = i.val := by simp; omega
          omega
        obtain ⟨pl2, hn2, hl2, hlk2, hc2⟩ :=
          note_spec pl1 pools (num b.address) .Live (by omega) hbump2
        have hpr2 := hback2 pl2 hl2
        refine ⟨back2 pl2, .live hsb hr hmut1 hn1 hact hmut2 hn2 rfl, by omega, pl2, hpr2,
          hl2.trans (hl1.trans hclen), fun j hj => ?_, fun a f hf hr2 => ?_⟩
        · have l2 := hlk2 j hj
          have l1 := hlk1 j (by omega)
          have l0 := hclk j (by omega)
          exact ⟨l2.1.trans (l1.1.trans l0.1), l2.2.trans (l1.2.trans l0.2)⟩
        · have h0 := hcnt a f hf (by omega)
          have c1 := hc1 a f hf (by omega)
          have c2 := hc2 a f hf hr2
          rw [hi1v, htake_succ, List.countP_append, List.countP_append]
          by_cases heq : a = num b.address
          · have ca1 := c1.2 heq
            have ca2 := c2.2 heq
            simp only [bumpLive, bumpRecorded] at ca1 ca2
            simp [heq, ha, ca2.1, ca2.2, ca1.1, ca1.2, h0.1, h0.2]
          · have cn1 := c1.1 heq
            have cn2 := c2.1 heq
            have hne' : num b.address ≠ a := Ne.symm heq
            simp [hne', ha, cn2.1, cn2.2, cn1.1, cn1.2, h0.1, h0.2])
    (fun i p hge ⟨hle, pl, hpr, hclen, hclk, hcnt⟩ => by
      have hieq : i.val = len.val := by omega
      exact ⟨pl, hpr, hclen, hclk, by simpa [hieq] using hcnt⟩)
  exact ⟨p', pl', hfold, hpr', hl', hlk', hcnt'⟩

private theorem build_declined_fold_exists (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (hpl : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
    (declined : D) (sd : Slice server.Declined) (pools : Slice server.config.PoolRow)
    (len : Usize)
    (hsd : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref declined = ok sd)
    (hlen : len.val ≤ sd.val.length)
    (p0 : Pl) (pl0 : Slice server.places.Place)
    (hpr0 : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p0 = ok pl0)
    (hsum : poolSum pools.val ≤ pl0.val.length) :
    ∃ p' pl',
      Loop.LoopFold len (BuildDeclinedStep inst declined pools) 0#usize p0 p' ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl0.val.length),
      (∀ idx (hidx : idx < pl'.val.length),
        (pl'.val[idx]'hidx).prev = (pl0.val[idx]'(by omega)).prev ∧
        (pl'.val[idx]'hidx).next = (pl0.val[idx]'(by omega)).next) ∧
      (∀ a f, server.places.find pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').live = (pl0.val[f.row.val]'(by omega)).live ∧
          (pl'.val[f.row.val]'hr').recorded = (pl0.val[f.row.val]'(by omega)).recorded) := by
  obtain ⟨p', hfold, pl', hpr', hl', hlk', hc'⟩ := Loop.LoopFold.exists_of_invariant
    (n := len) (Step := BuildDeclinedStep inst declined pools)
    (Inv := fun _ p =>
      ∃ pl, inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p = ok pl ∧
        ∃ (_hl : pl.val.length = pl0.val.length),
        (∀ idx (hidx : idx < pl.val.length),
          (pl.val[idx]'hidx).prev = (pl0.val[idx]'(by omega)).prev ∧
          (pl.val[idx]'hidx).next = (pl0.val[idx]'(by omega)).next) ∧
        (∀ a f, server.places.find pools a = ok (some f) →
          ∀ (hr' : f.row.val < pl.val.length),
            (pl.val[f.row.val]'hr').live = (pl0.val[f.row.val]'(by omega)).live ∧
            (pl.val[f.row.val]'hr').recorded = (pl0.val[f.row.val]'(by omega)).recorded))
    (Post := fun p =>
      ∃ pl, inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p = ok pl ∧
        ∃ (_hl : pl.val.length = pl0.val.length),
        (∀ idx (hidx : idx < pl.val.length),
          (pl.val[idx]'hidx).prev = (pl0.val[idx]'(by omega)).prev ∧
          (pl.val[idx]'hidx).next = (pl0.val[idx]'(by omega)).next) ∧
        (∀ a f, server.places.find pools a = ok (some f) →
          ∀ (hr' : f.row.val < pl.val.length),
            (pl.val[f.row.val]'hr').live = (pl0.val[f.row.val]'(by omega)).live ∧
            (pl.val[f.row.val]'hr').recorded = (pl0.val[f.row.val]'(by omega)).recorded))
    (i := 0#usize) (s := p0)
    ⟨pl0, hpr0, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
    (fun j _ p hjlt _ ⟨pl, hpr, hclen, hclk, hcc⟩ => by
      have hjb : j.val < sd.val.length := by omega
      have hr := index_ok sd j hjb
      set d := sd.val[j.val]'hjb
      obtain ⟨pl_ref, back, href0, hmut, hback⟩ := hpl p
      rw [hpr] at href0; cases Library.ok_inj href0
      obtain ⟨pl1, hn1, hl1, hlk1, hc1⟩ :=
        note_spec pl pools (num d.address) .Declined (by omega) (fun _ _ _ => trivial)
      have hpr1 := hback pl1 hl1
      refine ⟨back pl1, .noted hsd hr hmut hn1 rfl, pl1, hpr1, hl1.trans hclen,
        fun idx hidx => ?_, fun a f hf hr' => ?_⟩
      · have l1 := hlk1 idx hidx
        have l0 := hclk idx (by omega)
        exact ⟨l1.1.trans l0.1, l1.2.trans l0.2⟩
      · have c1 := hc1 a f hf hr'
        have c0 := hcc a f hf (by omega)
        by_cases heq : a = num d.address
        · have ce := c1.2 heq
          simp only [bumpLive, bumpRecorded] at ce
          exact ⟨(UScalar.eq_of_val_eq ce.1).trans c0.1,
            (UScalar.eq_of_val_eq ce.2).trans c0.2⟩
        · have cn := c1.1 heq
          exact ⟨cn.1.trans c0.1, cn.2.trans c0.2⟩)
    (fun _ _ _ h => h)
  exact ⟨p', pl', hfold, hpr', hl', hlk', hc'⟩

/-- `build_places` returns, establishes link closure `P`, and sets every pool
row's `recorded` and `live` counters to the exact counts in `bindings`. -/
theorem build_places_spec {P : Nat → Prop} (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (hpl : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (sb : Slice server.Binding) (sd : Slice server.Declined)
    (pl : Slice server.places.Place)
    (hsb : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.bindings = ok sb)
    (hblen : s.bindings_len.val ≤ sb.val.length)
    (hsd : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref s.declined = ok sd)
    (hdlen : s.declined_len.val ≤ sd.val.length)
    (hpr : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.places = ok pl)
    (hsum : poolSum config.pools.val ≤ s.heads.val)
    (hlen : s.heads.val + 2 * config.pools.val.length ≤ pl.val.length)
    (hP : ∀ j, P j ↔ j < poolSum config.pools.val ∨
      (s.heads.val ≤ j ∧ j < s.heads.val + 2 * config.pools.val.length)) :
    ∃ p' pl',
      server.upkeep.State.build_places inst s config =
        ok { s with places := p' } ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ a f, server.places.find config.pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').recorded.val =
            (sb.val.take s.bindings_len.val).countP (fun b => decide (num b.address = a)) ∧
          (pl'.val[f.row.val]'hr').live.val =
            (sb.val.take s.bindings_len.val).countP
              (fun b => decide (num b.address = a) && activeAt b (s.now_ms.val / 1000))) := by
  obtain ⟨pl0, back0, href0, hmut0, hback0⟩ := hpl s.places
  rw [hpr] at href0; cases Library.ok_inj href0
  obtain ⟨pl1, hrst, hl1, hclr⟩ := reset_spec pl config.pools s.heads hsum hlen
  have hpr1 := hback0 pl1 hl1
  obtain ⟨ns, hns, hnsv⟩ := Library.ok_of_spec (U64.div_spec s.now_ms (y := 1000#u64) (by simp))
  have hclock : server.receive.State.now_s inst
      { s with places := back0 pl1 } = ok ns := by
    rw [DhcpServerRecv.now_s_eq]; exact hns
  have hsum_le : poolSum config.pools.val ≤ Usize.max := le_trans (by omega) pl.property
  have hcnt0 : ∀ a f, server.places.find config.pools a = ok (some f) →
      ∀ (hr : f.row.val < pl1.val.length),
        (pl1.val[f.row.val]'hr).recorded.val =
          (sb.val.take 0).countP (fun b => decide (num b.address = a)) ∧
        (pl1.val[f.row.val]'hr).live.val =
          (sb.val.take 0).countP (fun b => decide (num b.address = a) && activeAt b ns.val) := by
    intro a f hf hr
    obtain ⟨res, hfd, hfb, -⟩ := find_spec config.pools a hsum_le
    rw [hf] at hfd; cases Library.ok_inj hfd
    have hfr := (hfb f rfl).2
    have hrc := hclr f.row.val (Or.inl hfr) hr
    simp [hrc.2.2.1, hrc.2.2.2]
  obtain ⟨p1, pl2, hb_fold, hpr2, hl2, hlk2, hcnt2⟩ :=
    build_binding_fold_exists inst hpl s.bindings sb config.pools s.bindings_len ns
      hsb hblen (back0 pl1) pl1 hpr1 (by omega) hcnt0
  obtain ⟨p2, pl3, hd_fold, hpr3, hl3, hlk3, hc3⟩ :=
    build_declined_fold_exists inst hpl s.declined sd config.pools s.declined_len
      hsd hdlen p1 pl2 hpr2 (by omega)
  obtain ⟨pl30, back1, href3, hmut1, hback1⟩ := hpl p2
  rw [hpr3] at href3; cases Library.ok_inj href3
  have hlinks3 : ∀ j (hj : j < pl3.val.length), P j →
      P (pl3.val[j]'hj).prev.val ∧ P (pl3.val[j]'hj).next.val := by
    intro j hj hpj
    have l3 := hlk3 j hj
    have l2 := hlk2 j (by omega)
    have hrc := hclr j ((hP j).1 hpj) (by omega)
    rw [l3.1, l3.2, l2.1, l2.2, hrc.1, hrc.2.1]
    exact ⟨hpj, hpj⟩
  obtain ⟨pl4, hlnk, hl4, hlk4, hc4⟩ :=
    link_all_spec pl3 config.pools s.heads hsum (by omega) hP hlinks3
  have hpr4 := hback1 pl4 hl4
  have hok : server.upkeep.State.build_places inst s config =
      ok { s with places := back1 pl4 } :=
    (build_places_effect inst s _ config).2 (.built hmut0 hrst hclock hb_fold hd_fold hmut1 hlnk)
  refine ⟨back1 pl4, pl4, hok, hpr4, hl4.trans (hl3.trans (hl2.trans hl1)), hlk4, ?_⟩
  intro a f hf hr'
  have c4 := hc4 f.row.val hr'
  have c3 := hc3 a f hf (by omega)
  have c2 := hcnt2 a f hf (by omega)
  have hnsv' : ns.val = s.now_ms.val / 1000 := by simpa using hnsv
  rw [c4.2, c3.2, c4.1, c3.1, ← hnsv']
  exact c2

/-! ## Non-counter unmark loops (`ended_offers`, `key_offers`, `probation_over`, `replaced`) -/

private theorem mark_noncount_step {P : Nat → Prop}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (hpl : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (pl : Slice server.places.Place) (a : U32)
    (m : server.places.Mark) (hm : m = .Unheld ∨ m = .Undeclined)
    (hpr : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.places = ok pl)
    (hsum : poolSum config.pools.val ≤ s.heads.val)
    (hlen : s.heads.val + 2 * config.pools.val.length ≤ pl.val.length)
    (hP : ∀ j, P j ↔ j < poolSum config.pools.val ∨
      (s.heads.val ≤ j ∧ j < s.heads.val + 2 * config.pools.val.length))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ p' pl',
      server.upkeep.State.mark inst s config a m =
        ok { s with places := p' } ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ a' f, server.places.find config.pools a' = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').live = (pl.val[f.row.val]'(by omega)).live ∧
          (pl'.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded) := by
  obtain ⟨pl0, back, href0, hmut, hback⟩ := hpl s.places
  rw [hpr] at href0; cases Library.ok_inj href0
  have hbump : ∀ f, server.places.find config.pools a = ok (some f) →
      ∀ (hr : f.row.val < pl.val.length), BumpOk (pl.val[f.row.val]'hr) m := by
    intro _ _ _; rcases hm with rfl | rfl <;> trivial
  obtain ⟨pl', hmk, hl', hlk', hc'⟩ := mark_spec pl config.pools s.heads a m hsum hlen hP hlinks
      hbump
  refine ⟨back pl', pl', mark_eq inst s config a m pl pl' back hmut hmk, hback pl' hl', hl', hlk',
      ?_⟩
  intro a' f hf hr'
  have c := hc' a' f hf hr'
  by_cases heq : a' = a
  · have ce := c.2 heq
    rcases hm with rfl | rfl <;>
      exact ⟨UScalar.eq_of_val_eq (by simpa [bumpLive] using ce.1),
        UScalar.eq_of_val_eq (by simpa [bumpRecorded] using ce.2)⟩
  · exact c.1 heq

private theorem fold_noncount_unmark {P : Nat → Prop}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (Step : Usize → server.State M B O D Pl J Po Va Pa Cl Cs Su → server.State M B O D Pl J Po Va Pa
        Cl Cs Su → Prop)
    (len : Usize) (s0 : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (hstep : ∀ i (p : Pl) (pl : Slice server.places.Place),
      i.val < len.val →
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p = ok pl →
      s0.heads.val + 2 * config.pools.val.length ≤ pl.val.length →
      (∀ j (hj : j < pl.val.length), P j →
        P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) →
      ∃ p' pl',
        Step i { s0 with places := p }
          { s0 with places := p' } ∧
        inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
        ∃ (_hl : pl'.val.length = pl.val.length),
        (∀ j (hj : j < pl'.val.length), P j →
          P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
        (∀ a f, server.places.find config.pools a = ok (some f) →
          ∀ (hr' : f.row.val < pl'.val.length),
            (pl'.val[f.row.val]'hr').live = (pl.val[f.row.val]'(by omega)).live ∧
            (pl'.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded))
    (p0 : Pl) (pl0 : Slice server.places.Place)
    (hpr0 : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p0 = ok pl0)
    (hlen0 : s0.heads.val + 2 * config.pools.val.length ≤ pl0.val.length)
    (hlinks0 : ∀ j (hj : j < pl0.val.length), P j →
      P (pl0.val[j]'hj).prev.val ∧ P (pl0.val[j]'hj).next.val) :
    ∃ p' pl',
      Loop.LoopFold len Step 0#usize
        { s0 with places := p0 }
        { s0 with places := p' } ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl0.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ a f, server.places.find config.pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').live = (pl0.val[f.row.val]'(by omega)).live ∧
          (pl'.val[f.row.val]'hr').recorded = (pl0.val[f.row.val]'(by omega)).recorded) := by
  obtain ⟨s', hfold, p', hs', pl', hpr', hl', hlk', hc'⟩ := Loop.LoopFold.exists_of_invariant
    (n := len) (Step := Step)
    (Inv := fun _ t =>
      ∃ p, t = { s0 with places := p } ∧
        ∃ pl, inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p = ok pl ∧
          ∃ (_hl : pl.val.length = pl0.val.length),
          (∀ j (hj : j < pl.val.length), P j →
            P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) ∧
          (∀ a f, server.places.find config.pools a = ok (some f) →
            ∀ (hr' : f.row.val < pl.val.length),
              (pl.val[f.row.val]'hr').live = (pl0.val[f.row.val]'(by omega)).live ∧
              (pl.val[f.row.val]'hr').recorded = (pl0.val[f.row.val]'(by omega)).recorded))
    (Post := fun t =>
      ∃ p, t = { s0 with places := p } ∧
        ∃ pl, inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p = ok pl ∧
          ∃ (_hl : pl.val.length = pl0.val.length),
          (∀ j (hj : j < pl.val.length), P j →
            P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) ∧
          (∀ a f, server.places.find config.pools a = ok (some f) →
            ∀ (hr' : f.row.val < pl.val.length),
              (pl.val[f.row.val]'hr').live = (pl0.val[f.row.val]'(by omega)).live ∧
              (pl.val[f.row.val]'hr').recorded = (pl0.val[f.row.val]'(by omega)).recorded))
    (i := 0#usize) (s := { s0 with places := p0 })
    ⟨p0, rfl, pl0, hpr0, rfl, hlinks0, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
    (fun i _ _ hilt _ ⟨p, ht, pl, hpr, hclen, hclk, hcc⟩ => by
      subst ht
      obtain ⟨p1, pl1, hst, hpr1, hl1, hlk1, hc1⟩ := hstep i p pl hilt hpr (by omega) hclk
      refine ⟨{ s0 with places := p1 }, hst,
        p1, rfl, pl1, hpr1, hl1.trans hclen, hlk1, fun a f hf hr' => ?_⟩
      have c1 := hc1 a f hf hr'
      have c0 := hcc a f hf (by omega)
      exact ⟨c1.1.trans c0.1, c1.2.trans c0.2⟩)
    (fun _ _ _ h => h)
  subst hs'
  exact ⟨p', pl', hfold, hpr', hl', hlk', hc'⟩

/-- `unmark_ended_offers` returns and preserves link closure `P` and all counters. -/
theorem unmark_ended_offers_spec {P : Nat → Prop}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (hpl : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (so : Slice server.Offer) (pl : Slice server.places.Place)
    (now_ms : U64)
    (hso : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers = ok so)
    (holen : s.offers_len.val ≤ so.val.length)
    (hpr : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.places = ok pl)
    (hsum : poolSum config.pools.val ≤ s.heads.val)
    (hlen : s.heads.val + 2 * config.pools.val.length ≤ pl.val.length)
    (hP : ∀ j, P j ↔ j < poolSum config.pools.val ∨
      (s.heads.val ≤ j ∧ j < s.heads.val + 2 * config.pools.val.length))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ p' pl',
      server.upkeep.State.unmark_ended_offers inst s config now_ms =
        ok { s with places := p' } ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ a f, server.places.find config.pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').live = (pl.val[f.row.val]'(by omega)).live ∧
          (pl'.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded) := by
  obtain ⟨p', pl', hfold, hpr', hl', hlk', hc'⟩ :=
    fold_noncount_unmark inst (UnmarkEndedOffersStep inst config now_ms) s.offers_len s config (by
      intro i p pl1 hilt hpr1 hlen1 hlinks1
      have hir : i.val < so.val.length := by omega
      have hr := index_ok so i hir
      set o := so.val[i.val]'hir
      by_cases hend : now_ms ≥ o.held_until_ms
      · obtain ⟨p2, pl2, hmk, hpr2, hl2, hlk2, hc2⟩ := mark_noncount_step inst hpl
          { s with places := p } config pl1 (num o.address) .Unheld
          (Or.inl rfl) hpr1 hsum hlen1 hP hlinks1
        exact ⟨p2, pl2, .ended hso hr (by simp [holdOver, hend]) hmk, hpr2, hl2, hlk2, hc2⟩
      · exact ⟨p, pl1, .kept hso hr (by simp [holdOver, hend]), hpr1, rfl, hlinks1,
          fun _ _ _ _ => ⟨rfl, rfl⟩⟩)
      s.places pl hpr hlen hlinks
  exact ⟨p', pl', (unmark_ended_offers_effect inst s config now_ms _).2 hfold, hpr', hl', hlk', hc'⟩

/-- `unmark_key_offers` returns and preserves link closure `P` and all counters. -/
theorem unmark_key_offers_spec {P : Nat → Prop}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (hpl : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (so : Slice server.Offer) (pl : Slice server.places.Place)
    (key : server.Key)
    (hso : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers = ok so)
    (holen : s.offers_len.val ≤ so.val.length)
    (hrows : ∀ o ∈ so.val.take s.offers_len.val, o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255)
    (hpr : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.places = ok pl)
    (hsum : poolSum config.pools.val ≤ s.heads.val)
    (hlen : s.heads.val + 2 * config.pools.val.length ≤ pl.val.length)
    (hP : ∀ j, P j ↔ j < poolSum config.pools.val ∨
      (s.heads.val ≤ j ∧ j < s.heads.val + 2 * config.pools.val.length))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ p' pl',
      server.upkeep.State.unmark_key_offers inst s config key =
        ok { s with places := p' } ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ a f, server.places.find config.pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').live = (pl.val[f.row.val]'(by omega)).live ∧
          (pl'.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded) := by
  obtain ⟨p', pl', hfold, hpr', hl', hlk', hc'⟩ :=
    fold_noncount_unmark inst (UnmarkKeyOffersStep inst config key) s.offers_len s config (by
      intro i p pl1 hilt hpr1 hlen1 hlinks1
      have hir : i.val < so.val.length := by omega
      have hr := index_ok so i hir
      set o := so.val[i.val]'hir
      have hmem : o ∈ so.val.take s.offers_len.val := by
        have hlt : i.val < (so.val.take s.offers_len.val).length := by simp; omega
        have hget : (so.val.take s.offers_len.val)[i.val]'hlt = o := by simp [o]
        rw [← hget]; exact List.getElem_mem hlt
      have hsk := same_key_eq o.key key (hrows o hmem) hk
      by_cases heq : keyOf o.key = keyOf key
      · have hskt : server.table.same_key o.key key = ok true := by simpa [heq] using hsk
        obtain ⟨p2, pl2, hmk, hpr2, hl2, hlk2, hc2⟩ := mark_noncount_step inst hpl
          { s with places := p } config pl1 (num o.address) .Unheld
          (Or.inl rfl) hpr1 hsum hlen1 hP hlinks1
        exact ⟨p2, pl2, .ended hso hr hskt hmk, hpr2, hl2, hlk2, hc2⟩
      · have hskf : server.table.same_key o.key key = ok false := by simpa [heq] using hsk
        exact ⟨p, pl1, .kept hso hr hskf, hpr1, rfl, hlinks1, fun _ _ _ _ => ⟨rfl, rfl⟩⟩)
      s.places pl hpr hlen hlinks
  exact ⟨p', pl', (unmark_key_offers_effect inst s config key _).2 hfold, hpr', hl', hlk', hc'⟩

/-- `unmark_probation_over` returns and preserves link closure `P` and all counters. -/
theorem unmark_probation_over_spec {P : Nat → Prop}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (hpl : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (sd : Slice server.Declined)
    (pl : Slice server.places.Place) (now_s : U64) (prob : Option U64)
    (hsd : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref s.declined = ok sd)
    (hdlen : s.declined_len.val ≤ sd.val.length)
    (htimes : ∀ d ∈ sd.val.take s.declined_len.val, d.at_s.val ≤ now_s.val)
    (hpr : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.places = ok pl)
    (hsum : poolSum config.pools.val ≤ s.heads.val)
    (hlen : s.heads.val + 2 * config.pools.val.length ≤ pl.val.length)
    (hP : ∀ j, P j ↔ j < poolSum config.pools.val ∨
      (s.heads.val ≤ j ∧ j < s.heads.val + 2 * config.pools.val.length))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ p' pl',
      server.upkeep.State.unmark_probation_over inst s config now_s prob =
        ok { s with places := p' } ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ a f, server.places.find config.pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').live = (pl.val[f.row.val]'(by omega)).live ∧
          (pl'.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded) := by
  obtain ⟨p', pl', hfold, hpr', hl', hlk', hc'⟩ :=
    fold_noncount_unmark inst (UnmarkProbationOverStep inst config now_s prob) s.declined_len s
        config (by
      intro i p pl1 hilt hpr1 hlen1 hlinks1
      have hir : i.val < sd.val.length := by omega
      have hr := index_ok sd i hir
      set d := sd.val[i.val]'hir
      have hmem : d ∈ sd.val.take s.declined_len.val := by
        have hlt : i.val < (sd.val.take s.declined_len.val).length := by simp; omega
        have hget : (sd.val.take s.declined_len.val)[i.val]'hlt = d := by simp [d]
        rw [← hget]; exact List.getElem_mem hlt
      obtain ⟨over, hover⟩ := probation_over_total d now_s prob (htimes d hmem)
      cases over with
      | true =>
        obtain ⟨p2, pl2, hmk, hpr2, hl2, hlk2, hc2⟩ := mark_noncount_step inst hpl
          { s with places := p } config pl1 (num d.address) .Undeclined
          (Or.inr rfl) hpr1 hsum hlen1 hP hlinks1
        exact ⟨p2, pl2, .ended hsd hr hover hmk, hpr2, hl2, hlk2, hc2⟩
      | false =>
        exact ⟨p, pl1, .kept hsd hr hover, hpr1, rfl, hlinks1, fun _ _ _ _ => ⟨rfl, rfl⟩⟩)
      s.places pl hpr hlen hlinks
  exact ⟨p', pl', (unmark_probation_over_effect inst s config now_s prob _).2 hfold, hpr', hl',
      hlk', hc'⟩

/-- `unmark_replaced` returns and preserves link closure `P` and all counters. -/
theorem unmark_replaced_spec {P : Nat → Prop} (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (hpl : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (so : Slice server.Offer) (pl : Slice server.places.Place)
    (offer : server.Offer)
    (hso : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers = ok so)
    (holen : s.offers_len.val ≤ so.val.length)
    (hrows : ∀ o ∈ so.val.take s.offers_len.val, o.key.length.val ≤ 255)
    (hk : offer.key.length.val ≤ 255)
    (hpr : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.places = ok pl)
    (hsum : poolSum config.pools.val ≤ s.heads.val)
    (hlen : s.heads.val + 2 * config.pools.val.length ≤ pl.val.length)
    (hP : ∀ j, P j ↔ j < poolSum config.pools.val ∨
      (s.heads.val ≤ j ∧ j < s.heads.val + 2 * config.pools.val.length))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ p' pl',
      server.upkeep.State.unmark_replaced inst s config offer =
        ok { s with places := p' } ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ a f, server.places.find config.pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').live = (pl.val[f.row.val]'(by omega)).live ∧
          (pl'.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded) := by
  obtain ⟨p', pl', hfold, hpr', hl', hlk', hc'⟩ :=
    fold_noncount_unmark inst (UnmarkReplacedStep inst config offer) s.offers_len s config (by
      intro i p pl1 hilt hpr1 hlen1 hlinks1
      have hir : i.val < so.val.length := by omega
      have hr := index_ok so i hir
      set o := so.val[i.val]'hir
      have hmem : o ∈ so.val.take s.offers_len.val := by
        have hlt : i.val < (so.val.take s.offers_len.val).length := by simp; omega
        have hget : (so.val.take s.offers_len.val)[i.val]'hlt = o := by simp [o]
        rw [← hget]; exact List.getElem_mem hlt
      have hrep := replaced_eq o offer.pool offer.key (num offer.address) (hrows o hmem) hk
      cases hkp : replacedKept offer.pool offer.key (num offer.address) o with
      | false =>
        have hrt : server.table.replaced o offer.pool offer.key (num offer.address) = ok true := by
          simpa [hkp] using hrep
        obtain ⟨p2, pl2, hmk, hpr2, hl2, hlk2, hc2⟩ := mark_noncount_step inst hpl
          { s with places := p } config pl1 (num o.address) .Unheld
          (Or.inl rfl) hpr1 hsum hlen1 hP hlinks1
        exact ⟨p2, pl2, .ended hso hr hrt hmk, hpr2, hl2, hlk2, hc2⟩
      | true =>
        have hrf : server.table.replaced o offer.pool offer.key (num offer.address) = ok false := by
          simpa [hkp] using hrep
        exact ⟨p, pl1, .kept hso hr hrf, hpr1, rfl, hlinks1, fun _ _ _ _ => ⟨rfl, rfl⟩⟩)
      s.places pl hpr hlen hlinks
  exact ⟨p', pl', (unmark_replaced_effect inst s config offer _).2 hfold, hpr', hl', hlk', hc'⟩

/-! ## `unmark_expired` -/

/-- A binding was active at `before_s` and is no longer active at `now_s`. -/
def expiredBetween (b : server.Binding) (before_s now_s : Nat) : Bool :=
  activeAt b before_s && !activeAt b now_s

/-- `unmark_expired` returns, preserves link closure `P` and `recorded`, and
subtracts from each row's `live` count the number of bindings for that address
that expired between `before_s` and `now_s`. -/
theorem unmark_expired_spec {P : Nat → Prop} (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (hpl : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (sb : Slice server.Binding) (pl : Slice server.places.Place)
    (before_s now_s : U64)
    (hsb : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.bindings = ok sb)
    (hblen : s.bindings_len.val ≤ sb.val.length)
    (hpr : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.places = ok pl)
    (hsum : poolSum config.pools.val ≤ s.heads.val)
    (hlen : s.heads.val + 2 * config.pools.val.length ≤ pl.val.length)
    (hP : ∀ j, P j ↔ j < poolSum config.pools.val ∨
      (s.heads.val ≤ j ∧ j < s.heads.val + 2 * config.pools.val.length))
    (hlinks : ∀ j (hj : j < pl.val.length), P j →
      P (pl.val[j]'hj).prev.val ∧ P (pl.val[j]'hj).next.val) :
    ∃ p' pl',
      server.upkeep.State.unmark_expired inst s config before_s now_s =
        ok { s with places := p' } ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      (∀ j (hj : j < pl'.val.length), P j →
        P (pl'.val[j]'hj).prev.val ∧ P (pl'.val[j]'hj).next.val) ∧
      (∀ a f, server.places.find config.pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').live.val =
            (pl.val[f.row.val]'(by omega)).live.val -
              (sb.val.take s.bindings_len.val).countP
                (fun b => decide (num b.address = a) && expiredBetween b before_s.val now_s.val) ∧
          (pl'.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded) := by
  obtain ⟨s', hfold, p', hs', pl', hpr', hl', hlk', hc'⟩ := Loop.LoopFold.exists_of_invariant
    (n := s.bindings_len) (Step := UnmarkExpiredStep inst config before_s now_s)
    (Inv := fun i t =>
      i.val ≤ s.bindings_len.val ∧
      ∃ p, t = { s with places := p } ∧
        ∃ cur, inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p = ok cur ∧
          ∃ (_hl : cur.val.length = pl.val.length),
          (∀ j (hj : j < cur.val.length), P j →
            P (cur.val[j]'hj).prev.val ∧ P (cur.val[j]'hj).next.val) ∧
          (∀ a f, server.places.find config.pools a = ok (some f) →
            ∀ (hr' : f.row.val < cur.val.length),
              (cur.val[f.row.val]'hr').live.val =
                (pl.val[f.row.val]'(by omega)).live.val -
                  (sb.val.take i.val).countP
                    (fun b => decide (num b.address = a) && expiredBetween b before_s.val
                      now_s.val) ∧
              (cur.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded))
    (Post := fun t =>
      ∃ p, t = { s with places := p } ∧
        ∃ cur, inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p = ok cur ∧
          ∃ (_hl : cur.val.length = pl.val.length),
          (∀ j (hj : j < cur.val.length), P j →
            P (cur.val[j]'hj).prev.val ∧ P (cur.val[j]'hj).next.val) ∧
          (∀ a f, server.places.find config.pools a = ok (some f) →
            ∀ (hr' : f.row.val < cur.val.length),
              (cur.val[f.row.val]'hr').live.val =
                (pl.val[f.row.val]'(by omega)).live.val -
                  (sb.val.take s.bindings_len.val).countP
                    (fun b => decide (num b.address = a) && expiredBetween b before_s.val
                      now_s.val) ∧
              (cur.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded))
    (i := 0#usize) (s := s)
    ⟨by simp, s.places, rfl, pl, hpr, rfl, hlinks, fun _ _ _ _ => by simp⟩
    (fun i i1 _ hilt hi1 ⟨hle, p, ht, cur, hcur, hclen, hclk, hcc⟩ => by
      subst ht
      have hi1v : i1.val = i.val + 1 := by
        obtain ⟨z, hz, hzv⟩ := Loop.loopIndex_next i s.bindings_len hilt
        rw [hz] at hi1; cases Library.ok_inj hi1; exact hzv
      have hib : i.val < sb.val.length := by omega
      have hr := index_ok sb i hib
      set b := sb.val[i.val]'hib
      have htake_succ : sb.val.take i1.val = sb.val.take i.val ++ [b] := by
        rw [hi1v, List.take_succ_eq_append_getElem hib]
      have ha1 := active_eq b before_s
      have ha2 := active_eq b now_s
      cases hb1 : activeAt b before_s.val <;> cases hb2 : activeAt b now_s.val
      · rw [hb1] at ha1; rw [hb2] at ha2
        refine ⟨{ s with places := p },
          .kept hsb hr (by simp [expires, ha1, ha2]), by omega, p, rfl, cur, hcur, hclen, hclk,
          fun a f hf hr' => ?_⟩
        have c0 := hcc a f hf hr'
        rw [htake_succ, List.countP_append, List.countP_singleton]
        simp [expiredBetween, hb1, hb2, c0.1, c0.2]
      · rw [hb1] at ha1; rw [hb2] at ha2
        refine ⟨{ s with places := p },
          .kept hsb hr (by simp [expires, ha1, ha2]), by omega, p, rfl, cur, hcur, hclen, hclk,
          fun a f hf hr' => ?_⟩
        have c0 := hcc a f hf hr'
        rw [htake_succ, List.countP_append, List.countP_singleton]
        simp [expiredBetween, hb1, hb2, c0.1, c0.2]
      · rw [hb1] at ha1; rw [hb2] at ha2
        obtain ⟨pl0, back, href0, hmut, hback⟩ := hpl p
        rw [hcur] at href0; cases Library.ok_inj href0
        obtain ⟨cur1, hmk, hl1, hlk1, hc1⟩ :=
          mark_spec cur config.pools s.heads (num b.address) .Unlive hsum (by omega) hP hclk
            (fun _ _ _ => trivial)
        have hmk_s := mark_eq inst { s with places := p } config
          (num b.address) .Unlive cur cur1 back hmut hmk
        have hpr1 := hback cur1 hl1
        refine ⟨{ s with places := back cur1 },
          .ended hsb hr (by simp [expires, ha1, ha2]) hmk_s, by omega, back cur1, rfl, cur1, hpr1,
          hl1.trans hclen, hlk1, fun a f hf hr' => ?_⟩
        have c1 := hc1 a f hf hr'
        have c0 := hcc a f hf (by omega)
        rw [htake_succ, List.countP_append, List.countP_singleton]
        by_cases heq : a = num b.address
        · have ce := c1.2 heq
          simp only [bumpLive, bumpRecorded] at ce
          refine ⟨?_, (UScalar.eq_of_val_eq ce.2).trans c0.2⟩
          rw [ce.1, c0.1]
          have hpred : (decide (num b.address = a) && expiredBetween b before_s.val now_s.val) =
            true := by
            simp [heq, expiredBetween, hb1, hb2]
          rw [hpred]
          simp only [↓reduceIte]
          omega
        · have cn := c1.1 heq
          have hne' : num b.address ≠ a := Ne.symm heq
          refine ⟨?_, cn.2.trans c0.2⟩
          have hpred : (decide (num b.address = a) && expiredBetween b before_s.val now_s.val) =
            false := by
            simp [hne']
          rw [hpred]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [cn.1, c0.1]
      · rw [hb1] at ha1; rw [hb2] at ha2
        refine ⟨{ s with places := p },
          .kept hsb hr (by simp [expires, ha1, ha2]), by omega, p, rfl, cur, hcur, hclen, hclk,
          fun a f hf hr' => ?_⟩
        have c0 := hcc a f hf hr'
        rw [htake_succ, List.countP_append, List.countP_singleton]
        simp [expiredBetween, hb1, hb2, c0.1, c0.2])
    (fun i t hge ⟨hle, p, ht, cur, hcur, hclen, hclk, hcc⟩ => by
      have hieq : i.val = s.bindings_len.val := by omega
      exact ⟨p, ht, cur, hcur, hclen, hclk, by simpa [hieq] using hcc⟩)
  subst hs'
  exact ⟨p', pl', (unmark_expired_effect inst s config before_s now_s _).2 hfold, hpr', hl', hlk',
      hc'⟩

end DhcpServerUpkeep

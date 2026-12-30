import Library
import DhcpEngine.Lemmas.Server.Places.Inv
import DhcpEngine.Effect.Server.Acknowledge.Commit

/-! # Places invariant across `release` and `commit`

`release_places_inv`: `unmark_live j` followed by marking row `j` released
returns and preserves `PlacesGeom` and `PlacesCounts`.

`commit_places_inv`: `acknowledge::Server::commit` (both overwriting a row
below `bindings_len` and growing `bindings_len` by one) returns with no
counter overflow and preserves `PlacesGeom` and `PlacesCounts`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerEffect DhcpServerPlaces
  DhcpServerUpkeep DhcpServerSound DhcpServerPlacesInv
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerPlacesCommit

variable {M B O D Pl J : Type}

/-- `unmark_live j` returns and decreases `live` at row `j`'s address when row
`j` is active, preserving `PlacesGeom` and `recorded`. -/
theorem unmark_live_step (inst : server.Memory M B O D Pl J) (laws : Laws inst)
    (s : server.Server M B O D Pl J) (sb : Slice server.Binding) (pl : Slice server.places.Place)
    (j : Usize)
    (hsb : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok sb)
    (hj : j.val < sb.val.length)
    (hpr : inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref s.arenas.places = ok pl)
    (hg : PlacesGeom inst s) :
    ∃ p' pl',
      server.upkeep.Server.unmark_live inst s j =
        ok { s with arenas := { s.arenas with places := p' } } ∧
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref p' = ok pl' ∧
      ∃ (_hl : pl'.val.length = pl.val.length),
      PlacesGeom inst { s with arenas := { s.arenas with places := p' } } ∧
      (∀ a f, server.places.find s.config.pools a = ok (some f) →
        ∀ (hr' : f.row.val < pl'.val.length),
          (pl'.val[f.row.val]'hr').recorded = (pl.val[f.row.val]'(by omega)).recorded ∧
          (pl'.val[f.row.val]'hr').live.val =
            if a = num (sb.val[j.val]'hj).address ∧ activeAt (sb.val[j.val]'hj) (nowOf s) = true
            then (pl.val[f.row.val]'(by omega)).live.val - 1
            else (pl.val[f.row.val]'(by omega)).live.val) := by
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpr
  obtain ⟨ns, hns, hnsv⟩ := DhcpServerEffect.ok_of_spec (U64.div_spec s.now_ms (y := 1000#u64) (by simp))
  have hnow : server.receive.Server.now_s inst s = ok ns := by
    rw [DhcpServerRecv.now_s_eq]; exact hns
  have hns_val : ns.val = nowOf s := by simpa [nowOf] using hnsv
  set b := sb.val[j.val]'hj
  have hact := active_eq b ns
  rw [hns_val] at hact
  cases ha : activeAt b (nowOf s) with
  | false =>
    rw [ha] at hact
    have hok : server.upkeep.Server.unmark_live inst s j = ok s :=
      (unmark_live_effect inst s j s).2 (.inactive hsb (DhcpServerEffect.index_ok sb j hj) hnow hact)
    exact ⟨s.arenas.places, pl, hok, hpr, rfl, hg, fun a f _ _ => by simp [b]⟩
  | true =>
    rw [ha] at hact
    obtain ⟨pl0, back, href0, hmut0, hback0⟩ := laws.places s.arenas.places
    rw [hpr] at href0; cases ok_inj href0
    obtain ⟨pl', hm', hl', hlk', hc'⟩ :=
      mark_spec (P := inPlaces (poolSum s.config.pools.val) s.heads.val s.config.pools.val.length)
        pl s.config.pools s.heads (num b.address) .Unlive hg.sum (hvp ▸ hg.len) (fun _ => Iff.rfl)
        (hvp ▸ hg.links) (fun _ _ _ => trivial)
    have hmk := mark_eq inst s (num b.address) .Unlive pl pl' back hmut0 hm'
    have hok : server.upkeep.Server.unmark_live inst s j =
        ok { s with arenas := { s.arenas with places := back pl' } } :=
      (unmark_live_effect inst s j _).2 (.live hsb (DhcpServerEffect.index_ok sb j hj) hnow hact hmk)
    have hpr' := hback0 pl' hl'
    have hvp' : placesOf inst { s with arenas := { s.arenas with places := back pl' } } = pl'.val :=
      viewOf_of _ _ _ hpr'
    refine ⟨back pl', pl', hok, hpr', hl',
      ⟨hg.sum, by rw [hvp', hl', ← hvp]; exact hg.len, by rw [hvp']; exact hlk'⟩,
      fun a f hf hr' => ?_⟩
    have c := hc' a f hf hr'
    by_cases heq : a = num b.address
    · have ce := c.2 heq
      simp only [bumpLive, bumpRecorded] at ce
      exact ⟨UScalar.eq_of_val_eq ce.2, by simp [b, heq, ce.1]⟩
    · have cn := c.1 heq
      exact ⟨cn.2, by simp [b, heq, cn.1]⟩

/-- `unmark_live j` followed by setting binding row `j` to `Released` returns
and preserves `PlacesGeom` and `PlacesCounts`. -/
theorem release_places_inv (inst : server.Memory M B O D Pl J) (laws : Laws inst)
    (s : server.Server M B O D Pl J) (j : Usize) (sb : Slice server.Binding)
    (backB : Slice server.Binding → B) (hj : j.val < s.bindings_len.val)
    (hblen : s.bindings_len.val ≤ sb.val.length)
    (hsb : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok sb)
    (hbackB : ∀ t : Slice server.Binding, t.val.length = sb.val.length →
      inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref (backB t) = ok t)
    (hg : PlacesGeom inst s) (hc : PlacesCounts inst s) :
    ∃ p',
      server.upkeep.Server.unmark_live inst s j =
        ok { s with arenas := { s.arenas with places := p' } } ∧
      let s' : server.Server M B O D Pl J :=
        { s with arenas := { s.arenas with
            bindings := backB (sb.set j { sb.val[j.val]'(by omega) with state := .Released }),
            places := p' } }
      PlacesGeom inst s' ∧ PlacesCounts inst s' := by
  obtain ⟨pl, _, hpr, -, -⟩ := laws.places s.arenas.places
  have hjb : j.val < sb.val.length := by omega
  obtain ⟨p', pl', hok, hpr', hl', hg', hc'⟩ := unmark_live_step inst laws s sb pl j hsb hjb hpr hg
  set b := sb.val[j.val]'hjb
  set sb' := sb.set j { b with state := .Released }
  have hsb'len : sb'.val.length = sb.val.length := by simp [sb', Slice.set_val_eq]
  have hsb'ref := hbackB sb' hsb'len
  have htake : sb'.val.take s.bindings_len.val =
      (sb.val.take s.bindings_len.val).set j.val { b with state := .Released } := by
    simp [sb', Slice.set_val_eq, List.take_set]
  have hjtake : j.val < (sb.val.take s.bindings_len.val).length := by simp; omega
  have hget : (sb.val.take s.bindings_len.val)[j.val]'hjtake = b := by simp [b]
  refine ⟨p', hok, ⟨hg'.sum, hg'.len, hg'.links⟩, ⟨?_, ?_⟩⟩
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by simpa [placesOf, viewOf, hpr'] using hr'
    have hr0 : f.row.val < (placesOf inst s).length := by simp [placesOf, viewOf, hpr]; omega
    have h0 := hc.recorded a f hf hr0
    have hrec := (hc' a f hf hr1).1
    have hcp := Library.countP_set_eq (sb.val.take s.bindings_len.val)
      (fun x => decide (num x.address = a)) j.val hjtake { b with state := .Released }
    rw [hget] at hcp
    have hsame : (sb'.val.take s.bindings_len.val).countP (fun x => decide (num x.address = a)) =
        (sb.val.take s.bindings_len.val).countP (fun x => decide (num x.address = a)) := by
      rw [htake]; dsimp only at hcp; omega
    simpa [placesOf, rowsOf, viewOf, hpr, hpr', hsb, hsb'ref, hrec, hsame] using h0
  · intro a f hf hr'
    have hr1 : f.row.val < pl'.val.length := by simpa [placesOf, viewOf, hpr'] using hr'
    have hr0 : f.row.val < (placesOf inst s).length := by simp [placesOf, viewOf, hpr]; omega
    have h0 := hc.live a f hf hr0
    have hlv := (hc' a f hf hr1).2
    have hcp := Library.countP_set_eq (sb.val.take s.bindings_len.val)
      (fun x => decide (num x.address = a) && rowActive x (nowOf s)) j.val hjtake
      { b with state := .Released }
    rw [hget] at hcp
    have hrelF : (decide (num b.address = a) && rowActive { b with state := .Released } (nowOf s)) =
      false := by
      simp [rowActive]
    simp only [hrelF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcp
    have h0' : (pl.val[f.row.val]'(by omega)).live.val ≤
        (sb.val.take s.bindings_len.val).countP
          (fun x => decide (num x.address = a) && rowActive x (nowOf s)) := by
      simpa [placesOf, rowsOf, viewOf, hpr, hsb] using h0
    have hgoal : (pl'.val[f.row.val]'hr1).live.val ≤
        (sb'.val.take s.bindings_len.val).countP
          (fun x => decide (num x.address = a) && rowActive x (nowOf s)) := by
      rw [htake, hlv]
      by_cases ha : a = num b.address
      · subst ha
        cases hact : activeAt b (nowOf s)
        · have hra : rowActive b (nowOf s) = false := by rw [rowActive_eq_activeAt]; exact hact
          simp only [Bool.false_eq_true, and_false, ↓reduceIte]
          simp only [decide_true, hra, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero] at hcp
          omega
        · have hra : rowActive b (nowOf s) = true := by rw [rowActive_eq_activeAt]; exact hact
          simp only [and_self, ↓reduceIte]
          simp only [decide_true, hra, Bool.and_true, ↓reduceIte] at hcp
          omega
      · have hne : num b.address ≠ a := Ne.symm ha
        simp only [ha, false_and, ↓reduceIte]
        simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero] at hcp
        omega
    simpa [placesOf, rowsOf, nowOf, viewOf, hpr', hsb'ref] using hgoal

/-- `commit slot nb` returns from any state with `slot ≤ bindings_len`,
`slot < bindings.length`, `PlacesGeom` and `PlacesCounts`, writing `nb` at
`slot` (growing `bindings_len` when `slot = bindings_len`) and preserving
`PlacesGeom` and `PlacesCounts`. -/
theorem commit_places_inv (inst : server.Memory M B O D Pl J) (laws : Laws inst)
    (s : server.Server M B O D Pl J) (slot : Usize) (nb : server.Binding)
    (sb : Slice server.Binding) (backB : Slice server.Binding → B)
    (hsb : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok sb)
    (hmutB : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s.arenas.bindings = ok (sb, backB))
    (hbackB : ∀ t : Slice server.Binding, t.val.length = sb.val.length →
      inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref (backB t) = ok t)
    (hblen : s.bindings_len.val ≤ sb.val.length)
    (hsl : slot.val ≤ s.bindings_len.val) (hslb : slot.val < sb.val.length)
    (hg : PlacesGeom inst s) (hc : PlacesCounts inst s) :
    ∃ (p' : Pl) (newLen : Usize),
      newLen.val = (if slot.val = s.bindings_len.val then s.bindings_len.val + 1 else s.bindings_len.val) ∧
      server.acknowledge.Server.commit inst s slot nb =
        ok { s with
              bindings_len := newLen
              arenas := { s.arenas with bindings := backB (sb.set slot nb), places := p' } } ∧
      PlacesGeom inst { s with
        bindings_len := newLen
        arenas := { s.arenas with bindings := backB (sb.set slot nb), places := p' } } ∧
      PlacesCounts inst { s with
        bindings_len := newLen
        arenas := { s.arenas with bindings := backB (sb.set slot nb), places := p' } } := by
  obtain ⟨pl, _, hpr, -, -⟩ := laws.places s.arenas.places
  have hvp : placesOf inst s = pl.val := viewOf_of _ _ _ hpr
  have hmax := sb.property
  obtain ⟨s0, hs0, hs0v⟩ := DhcpServerEffect.ok_of_spec (Slice.update_spec sb slot nb hslb)
  have hup : Slice.update sb slot nb = ok (sb.set slot nb) := hs0v ▸ hs0
  set sb' := sb.set slot nb
  have hsb'len : sb'.val.length = sb.val.length := by simp [sb', Slice.set_val_eq]
  have hsb'ref := hbackB sb' hsb'len
  obtain ⟨ns, hns, hnsv⟩ := DhcpServerEffect.ok_of_spec (U64.div_spec s.now_ms (y := 1000#u64) (by simp))
  have hns_val : ns.val = nowOf s := by simpa [nowOf] using hnsv
  -- Shared helper for the `mark_binding` tail once `sMid` has `PlacesGeom` and counts
  -- bounded by `(countP_new - [a = nb.address])` for recorded and `(countP_new_live - [a = nb.address ∧ active])` for live.
  have htail : ∀ (newLen : Usize) (pMid : Pl) (plMid : Slice server.places.Place),
      let sMid : server.Server M B O D Pl J :=
        { s with bindings_len := newLen, arenas := { s.arenas with bindings := backB sb', places := pMid } }
      inst.coreconvertAsRefSelf_PlacesSlicePlaceInst.as_ref pMid = ok plMid →
      newLen.val ≤ sb'.val.length →
      PlacesGeom inst sMid →
      (∀ a f, server.places.find s.config.pools a = ok (some f) →
        ∀ (hr : f.row.val < plMid.val.length),
          (plMid.val[f.row.val]'hr).recorded.val + (if a = num nb.address then 1 else 0) ≤
            (sb'.val.take newLen.val).countP (fun b => decide (num b.address = a)) ∧
          (plMid.val[f.row.val]'hr).live.val +
              (if a = num nb.address ∧ activeAt nb (nowOf s) = true then 1 else 0) ≤
            (sb'.val.take newLen.val).countP
              (fun b => decide (num b.address = a) && rowActive b (nowOf s))) →
      ∃ p',
        server.upkeep.Server.mark_binding inst sMid nb =
          ok { sMid with arenas := { sMid.arenas with places := p' } } ∧
        PlacesGeom inst { sMid with arenas := { sMid.arenas with places := p' } } ∧
        PlacesCounts inst { sMid with arenas := { sMid.arenas with places := p' } } := by
    intro newLen pMid plMid sMid hprMid hnewLen hgMid hcntMid
    obtain ⟨pl0, back0, href0, hmut0, hback0⟩ := laws.places pMid
    rw [hprMid] at href0; cases ok_inj href0
    have hvpMid : placesOf inst sMid = plMid.val := viewOf_of _ _ _ hprMid
    have hbumpR : ∀ f, server.places.find s.config.pools (num nb.address) = ok (some f) →
        ∀ (hr : f.row.val < plMid.val.length), BumpOk (plMid.val[f.row.val]'hr) .Recorded := by
      intro f hf hr
      have h1 := (hcntMid (num nb.address) f hf hr).1
      simp only [↓reduceIte] at h1
      have hle : (sb'.val.take newLen.val).countP
        (fun b => decide (num b.address = num nb.address)) ≤
          sb'.val.length := by
        calc _ ≤ (sb'.val.take newLen.val).length := List.countP_le_length
          _ ≤ sb'.val.length := by simp
      have hmax' := sb'.property
      unfold BumpOk
      scalar_tac
    obtain ⟨pl1, hm1, hl1, hlk1, hc1⟩ :=
      mark_spec (P := inPlaces (poolSum s.config.pools.val) s.heads.val s.config.pools.val.length)
        plMid s.config.pools s.heads (num nb.address) .Recorded hgMid.sum (hvpMid ▸ hgMid.len)
        (fun _ => Iff.rfl) (hvpMid ▸ hgMid.links) hbumpR
    have hmk1 := mark_eq inst sMid (num nb.address) .Recorded plMid pl1 back0 hmut0 hm1
    have hpr1 := hback0 pl1 hl1
    set s1 : server.Server M B O D Pl J :=
      { sMid with arenas := { sMid.arenas with places := back0 pl1 } }
    have hvp1 : placesOf inst s1 = pl1.val := viewOf_of _ _ _ hpr1
    have hnow1 : server.receive.Server.now_s inst s1 = ok ns := by
      rw [DhcpServerRecv.now_s_eq]; exact hns
    have hact := active_eq nb ns
    rw [hns_val] at hact
    cases ha : activeAt nb (nowOf s) with
    | false =>
      rw [ha] at hact
      have hmb : server.upkeep.Server.mark_binding inst sMid nb = ok s1 :=
        (mark_binding_effect inst sMid nb s1).2 (.inactive hmk1 hnow1 hact)
      refine ⟨back0 pl1, hmb,
        ⟨hgMid.sum, by rw [hvp1, hl1, ← hvpMid]; exact hgMid.len, by rw [hvp1]; exact hlk1⟩,
        ⟨?_, ?_⟩⟩
      · intro a f hf hr
        have hr1 : f.row.val < pl1.val.length := by rwa [hvp1] at hr
        have h0 := (hcntMid a f hf (by omega)).1
        have c1 := hc1 a f hf hr1
        have hrec : (pl1.val[f.row.val]'hr1).recorded.val =
            (plMid.val[f.row.val]'(by omega)).recorded.val +
              (if a = num nb.address then 1 else 0) := by
          by_cases heq : a = num nb.address
          · simpa [heq, bumpRecorded] using (c1.2 heq).2
          · simp [heq, (c1.1 heq).2]
        simpa [s1, sMid, placesOf, rowsOf, viewOf, hpr1, hsb'ref, hrec] using h0
      · intro a f hf hr
        have hr1 : f.row.val < pl1.val.length := by rwa [hvp1] at hr
        have h0 := (hcntMid a f hf (by omega)).2
        simp only [ha, Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero] at h0
        have c1 := hc1 a f hf hr1
        have hlv : (pl1.val[f.row.val]'hr1).live.val = (plMid.val[f.row.val]'(by omega)).live.val := by
          by_cases heq : a = num nb.address
          · simpa [bumpLive] using (c1.2 heq).1
          · exact congrArg UScalar.val (c1.1 heq).1
        simpa [s1, sMid, placesOf, rowsOf, nowOf, viewOf, hpr1, hsb'ref, hlv] using h0
    | true =>
      rw [ha] at hact
      obtain ⟨pl1', back1, href1, hmut1, hback1⟩ := laws.places (back0 pl1)
      rw [hpr1] at href1; cases ok_inj href1
      have hbumpL : ∀ f, server.places.find s.config.pools (num nb.address) = ok (some f) →
          ∀ (hr : f.row.val < pl1.val.length), BumpOk (pl1.val[f.row.val]'hr) .Live := by
        intro f hf hr
        have h0 := (hcntMid (num nb.address) f hf (by omega)).2
        simp only [ha, and_self, ↓reduceIte] at h0
        have h1 := (hc1 (num nb.address) f hf hr).2 rfl
        simp only [bumpLive] at h1
        have hle : (sb'.val.take newLen.val).countP
            (fun b => decide (num b.address = num nb.address) && rowActive b (nowOf s)) ≤
            sb'.val.length := by
          calc _ ≤ (sb'.val.take newLen.val).length := List.countP_le_length
            _ ≤ sb'.val.length := by simp
        have hmax' := sb'.property
        unfold BumpOk
        scalar_tac
      obtain ⟨pl2, hm2, hl2, hlk2, hc2⟩ :=
        mark_spec (P := inPlaces (poolSum s.config.pools.val) s.heads.val s.config.pools.val.length)
          pl1 s.config.pools s.heads (num nb.address) .Live
            hgMid.sum (by rw [hl1, ← hvpMid]; exact hgMid.len)
          (fun _ => Iff.rfl) hlk1 hbumpL
      have hmk2 := mark_eq inst s1 (num nb.address) .Live pl1 pl2 back1 hmut1 hm2
      have hpr2 := hback1 pl2 hl2
      have hmb : server.upkeep.Server.mark_binding inst sMid nb =
          ok { sMid with arenas := { sMid.arenas with places := back1 pl2 } } :=
        (mark_binding_effect inst sMid nb _).2 (.live hmk1 hnow1 hact hmk2)
      have hvp2 : placesOf inst { sMid with arenas := { sMid.arenas with places := back1 pl2 } } =
          pl2.val := viewOf_of _ _ _ hpr2
      refine ⟨back1 pl2, hmb,
        ⟨hgMid.sum, by rw [hvp2, hl2, hl1, ← hvpMid]; exact hgMid.len, by rw [hvp2]; exact hlk2⟩,
        ⟨?_, ?_⟩⟩
      · intro a f hf hr
        have hr2 : f.row.val < pl2.val.length := by rwa [hvp2] at hr
        have h0 := (hcntMid a f hf (by omega)).1
        have c1 := hc1 a f hf (by omega)
        have c2 := hc2 a f hf hr2
        have hrec : (pl2.val[f.row.val]'hr2).recorded.val =
            (plMid.val[f.row.val]'(by omega)).recorded.val +
              (if a = num nb.address then 1 else 0) := by
          by_cases heq : a = num nb.address
          · have e2 := (c2.2 heq).2; have e1 := (c1.2 heq).2
            simp only [bumpRecorded] at e1 e2; simp [heq, e2, e1]
          · have n2 := (c2.1 heq).2; have n1 := (c1.1 heq).2
            simp [heq, n2, n1]
        simpa [sMid, placesOf, rowsOf, viewOf, hpr2, hsb'ref, hrec] using h0
      · intro a f hf hr
        have hr2 : f.row.val < pl2.val.length := by rwa [hvp2] at hr
        have h0 := (hcntMid a f hf (by omega)).2
        have c1 := hc1 a f hf (by omega)
        have c2 := hc2 a f hf hr2
        have hlv : (pl2.val[f.row.val]'hr2).live.val =
            (plMid.val[f.row.val]'(by omega)).live.val + (if a = num nb.address then 1 else 0) := by
          by_cases heq : a = num nb.address
          · have e2 := (c2.2 heq).1; have e1 := (c1.2 heq).1
            simp only [bumpLive] at e1 e2; simp [heq, e2, e1]
          · have n2 := (c2.1 heq).1; have n1 := (c1.1 heq).1
            simp [heq, n2, n1]
        simp only [ha, and_true] at h0
        simpa [sMid, placesOf, rowsOf, nowOf, viewOf, hpr2, hsb'ref, hlv] using h0
  have hvb : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings = sb.val :=
    viewOf_of _ _ _ hsb
  by_cases hgrow : slot.val = s.bindings_len.val
  · -- Grow case: `slot = s.bindings_len`
    have hseq : slot = s.bindings_len := UScalar.eq_of_val_eq hgrow
    obtain ⟨n, hn, hnv⟩ := next s.bindings_len (by scalar_tac)
    have htake : sb'.val.take n.val = sb.val.take s.bindings_len.val ++ [nb] := by
      have h1 : sb'.val.take n.val = sb'.val.take s.bindings_len.val ++ [sb'.val[s.bindings_len.val]'(by omega)] := by
        rw [hnv, List.take_succ_eq_append_getElem (by omega)]
      have h2 : sb'.val.take s.bindings_len.val = sb.val.take s.bindings_len.val := by
        apply List.ext_getElem
        · simp [sb', Slice.set_val_eq]
        · intro i hi1 hi2
          simp only [List.length_take] at hi1
          simp [sb', Slice.set_val_eq, List.getElem_set_ne (by omega : slot.val ≠ i)]
      have h3 : sb'.val[s.bindings_len.val]'(by omega) = nb := by
        simp [sb', Slice.set_val_eq, ← hgrow]
      rw [h1, h2, h3]
    obtain ⟨p', hmb, hg', hc'⟩ := htail n s.arenas.places pl hpr (by omega)
      ⟨hg.sum, hg.len, hg.links⟩ (by
      intro a f hf hr
      have hr0 : f.row.val < (placesOf inst s).length := by rwa [hvp]
      have h0r := hc.recorded a f hf hr0
      have h0l := hc.live a f hf hr0
      rw [htake, List.countP_append, List.countP_append, List.countP_singleton, List.countP_singleton]
      simp only [rowsOf, hvp, hvb] at h0r h0l
      constructor
      · by_cases ha : a = num nb.address
        · subst ha; simp; omega
        · have hne : num nb.address ≠ a := Ne.symm ha
          simp only [ha, hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
      · rw [rowActive_eq_activeAt]
        by_cases ha : a = num nb.address
        · subst ha
          cases hact : activeAt nb (nowOf s)
          · simp only [decide_true, Bool.and_false, Bool.false_eq_true, and_false,
              ↓reduceIte, Nat.add_zero]
            omega
          · simp only [decide_true, Bool.and_true, and_self, ↓reduceIte]
            omega
        · have hne : num nb.address ≠ a := Ne.symm ha
          simp only [ha, hne, decide_false, Bool.false_and, Bool.false_eq_true, false_and,
            ↓reduceIte, Nat.add_zero]
          omega)
    have hcom : server.acknowledge.Server.commit inst s slot nb =
        ok { s with
          bindings_len := n
          arenas := { s.arenas with bindings := backB sb', places := p' } } :=
      (DhcpServerAck.commit_effect inst s slot nb _).2 (.grow hseq hmutB hup hn hmb)
    exact ⟨p', n, by simp [hgrow, hnv], hcom, hg', hc'⟩
  · -- Overwrite case: `slot < s.bindings_len`
    have hsl_lt : slot < s.bindings_len := (UScalar.lt_equiv _ _).2 (by omega)
    have hsl_ne : slot ≠ s.bindings_len := fun h => hgrow (congrArg UScalar.val h)
    obtain ⟨p1, pl1, hu1, hpr1, hl1, hg1, hcnt1⟩ :=
      unmark_live_step inst laws s sb pl slot hsb hslb hpr hg
    set s1 : server.Server M B O D Pl J := { s with arenas := { s.arenas with places := p1 } }
    set old := sb.val[slot.val]'hslb
    -- Step 2: `unmark_recorded` on `s1`
    obtain ⟨pl1', back1, href1, hmut1, hback1⟩ := laws.places p1
    rw [hpr1] at href1; cases ok_inj href1
    have hvp1 : placesOf inst s1 = pl1.val := viewOf_of _ _ _ hpr1
    obtain ⟨pl2, hm2, hl2, hlk2, hcnt2⟩ :=
      mark_spec (P := inPlaces (poolSum s.config.pools.val) s.heads.val s.config.pools.val.length)
        pl1 s.config.pools s.heads (num old.address) .Unrecorded hg1.sum (hvp1 ▸ hg1.len)
        (fun _ => Iff.rfl) (hvp1 ▸ hg1.links) (fun _ _ _ => trivial)
    have hmk2 := mark_eq inst s1 (num old.address) .Unrecorded pl1 pl2 back1 hmut1 hm2
    have hu2 : server.upkeep.Server.unmark_recorded inst s1 slot =
        ok { s1 with arenas := { s1.arenas with places := back1 pl2 } } :=
      (unmark_recorded_effect inst s1 slot _).2 (.unmarked hsb (DhcpServerEffect.index_ok sb slot hslb) hmk2)
    have hpr2 := hback1 pl2 hl2
    set p2 := back1 pl2
    have hg2 : PlacesGeom inst { s with
        bindings_len := s.bindings_len
        arenas := { s.arenas with bindings := backB sb', places := p2 } } :=
      ⟨hg.sum, by simp [placesOf, viewOf, hpr2, hl2, hl1, ← hvp]; exact hg.len,
        by simp [placesOf, viewOf, hpr2]; exact hlk2⟩
    have htake : sb'.val.take s.bindings_len.val =
        (sb.val.take s.bindings_len.val).set slot.val nb := by
      simp [sb', Slice.set_val_eq, List.take_set]
    have hsltake : slot.val < (sb.val.take s.bindings_len.val).length := by simp; omega
    have hget : (sb.val.take s.bindings_len.val)[slot.val]'hsltake = old := by simp [old]
    obtain ⟨p', hmb, hg', hc'⟩ := htail s.bindings_len p2 pl2 hpr2 (by omega) hg2 (by
      intro a f hf hr
      have hr0 : f.row.val < (placesOf inst s).length := by rw [hvp]; omega
      have h0r := hc.recorded a f hf hr0
      have h0l := hc.live a f hf hr0
      simp only [rowsOf, hvp, hvb] at h0r h0l
      have c1 := hcnt1 a f hf (by omega)
      have c2 := hcnt2 a f hf hr
      have hcpR := Library.countP_set_eq (sb.val.take s.bindings_len.val)
        (fun b => decide (num b.address = a)) slot.val hsltake nb
      have hcpL := Library.countP_set_eq (sb.val.take s.bindings_len.val)
        (fun b => decide (num b.address = a) && rowActive b (nowOf s)) slot.val hsltake nb
      rw [hget] at hcpR hcpL
      rw [htake]
      constructor
      · have hrec2 : (pl2.val[f.row.val]'hr).recorded.val =
            if a = num old.address then (pl.val[f.row.val]'(by omega)).recorded.val - 1
            else (pl.val[f.row.val]'(by omega)).recorded.val := by
          by_cases ha : a = num old.address
          · have e := (c2.2 ha).2
            simp only [bumpRecorded] at e
            simp only [ha, ↓reduceIte, e, c1.1]
          · simp only [ha, ↓reduceIte, (c2.1 ha).2, c1.1]
        rw [hrec2]
        by_cases hao : a = num old.address <;> by_cases han : a = num nb.address
        · subst hao
          have hge : 1 ≤ (sb.val.take s.bindings_len.val).countP
              (fun b => decide (num b.address = num old.address)) := by
            have hmem : old ∈ sb.val.take s.bindings_len.val := by
              rw [← hget]; exact List.getElem_mem hsltake
            have : 0 < (sb.val.take s.bindings_len.val).countP
                (fun b => decide (num b.address = num old.address)) :=
              List.countP_pos_iff.2 ⟨old, hmem, decide_eq_true rfl⟩
            omega
          simp [← han, -DhcpAddress.num_inj] at hcpR ⊢
          omega
        · subst hao
          have hne : num nb.address ≠ num old.address := Ne.symm han
          simp [han, hne, -DhcpAddress.num_inj] at hcpR ⊢
          omega
        · subst han
          have hne : num old.address ≠ num nb.address := Ne.symm hao
          simp [hao, hne, -DhcpAddress.num_inj] at hcpR ⊢
          omega
        · have hne1 : num old.address ≠ a := Ne.symm hao
          have hne2 : num nb.address ≠ a := Ne.symm han
          simp [hao, han, hne1, hne2] at hcpR ⊢
          omega
      · have hlv2 : (pl2.val[f.row.val]'hr).live.val =
            if a = num old.address ∧ activeAt old (nowOf s) = true
            then (pl.val[f.row.val]'(by omega)).live.val - 1
            else (pl.val[f.row.val]'(by omega)).live.val := by
          have heq12 : (pl2.val[f.row.val]'hr).live.val = (pl1.val[f.row.val]'(by omega)).live.val := by
            by_cases ha : a = num old.address
            · simpa [bumpLive] using (c2.2 ha).1
            · exact congrArg UScalar.val (c2.1 ha).1
          rw [heq12, c1.2]
        rw [hlv2]
        have hroOld : rowActive old (nowOf s) = activeAt old (nowOf s) := rowActive_eq_activeAt _ _
        have hroNb : rowActive nb (nowOf s) = activeAt nb (nowOf s) := rowActive_eq_activeAt _ _
        rw [hroOld, hroNb] at hcpL
        have hposL : a = num old.address → activeAt old (nowOf s) = true →
            1 ≤ (sb.val.take s.bindings_len.val).countP
              (fun b => decide (num b.address = a) && rowActive b (nowOf s)) := by
          intro hao hoA
          have hmem : old ∈ sb.val.take s.bindings_len.val := by
            rw [← hget]; exact List.getElem_mem hsltake
          have : 0 < (sb.val.take s.bindings_len.val).countP
              (fun b => decide (num b.address = a) && rowActive b (nowOf s)) :=
            List.countP_pos_iff.2 ⟨old, hmem, by
              rw [rowActive_eq_activeAt, hao, hoA]; simp only [decide_true, Bool.and_true]⟩
          omega
        by_cases hao : a = num old.address <;> by_cases han : a = num nb.address <;>
          cases hoA : activeAt old (nowOf s) <;> cases hnA : activeAt nb (nowOf s)
        all_goals (
          try (have hge := hposL hao hoA)
          try (have hne1 : num old.address ≠ a := Ne.symm hao)
          try (have hne2 : num nb.address ≠ a := Ne.symm han)
          try subst hao
          try subst han
          try rw [han] at hge
          simp [*, -DhcpAddress.num_inj] at hcpL h0l ⊢
          omega))
    have hcom : server.acknowledge.Server.commit inst s slot nb =
        ok { s with
          bindings_len := s.bindings_len
          arenas := { s.arenas with bindings := backB sb', places := p' } } :=
      (DhcpServerAck.commit_effect inst s slot nb _).2
        (.overwrite hsl_lt hu1 hu2 hmutB hup hsl_ne hmb)
    exact ⟨p', s.bindings_len, by simp [hgrow], hcom, hg', hc'⟩

end DhcpServerPlacesCommit

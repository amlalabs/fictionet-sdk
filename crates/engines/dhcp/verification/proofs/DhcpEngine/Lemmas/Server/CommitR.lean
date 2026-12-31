import DhcpEngine.Lemmas.Server.Request.B
import DhcpEngine.Inv.Server.Frame

/-! # A committed binding as the spec sees it

`commit` writes one row (`Written`): the client's own row, the row just
past the bindings in use, or a row whose lease is not live. Then
(`commit_db`, `commit_inv`): the client's key reads the new binding, every
other key reads what it read before or, for the one closed record the
row held, nothing; the invariant holds again. `forget_offer` changes no
lease (`forget_same`, `forget_inv`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTableR
  DhcpServerConfigR DhcpServerRequestA DhcpServerRequestB

namespace DhcpServerCommitR

/-! ## One row written -/

/-- `L'` is the rows `L` with `nb` written at row `sl`. -/
structure Written {α : Type _} (L L' : List α) (sl : Nat) (nb : α) : Prop where
  at_slot : L'[sl]? = some nb
  others : ∀ i, i ≠ sl → L'[i]? = L[i]?

theorem written_mem {α : Type _} {L L' : List α} {sl : Nat} {nb : α} (h : Written L L' sl nb)
    (b : α) (hb : b ∈ L') : b = nb ∨ b ∈ L := by
  obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hb
  have hget : L'[i]? = some b := by rw [List.getElem?_eq_getElem hi, hib]
  by_cases his : i = sl
  · subst his
    rw [h.at_slot] at hget
    cases hget
    exact Or.inl rfl
  · rw [h.others i his] at hget
    exact Or.inr (List.mem_of_getElem? hget)

theorem pairwise_get {α : Type _} (R : α → α → Prop) (l : List α) :
    l.Pairwise R ↔ ∀ (i j : Nat) (x y : α), i < j → l[i]? = some x → l[j]? = some y → R x y := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j x y hij hx hy
    obtain ⟨hi, hix⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hj, hjy⟩ := List.getElem?_eq_some_iff.1 hy
    rw [← hix, ← hjy]
    exact h i j hi hj hij
  · intro h i j hi hj hij
    exact h i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

/-- Keys stay distinct when the written row's key is no other row's. -/
theorem written_pairwise {α β : Type _} (f : α → β) {L L' : List α} {sl : Nat} {nb : α}
    (h : Written L L' sl nb) (hL : L.Pairwise (fun a b => f a ≠ f b))
    (hnew : ∀ (i : Nat) y, i ≠ sl → L[i]? = some y → f y ≠ f nb) :
    L'.Pairwise (fun a b => f a ≠ f b) := by
  rw [pairwise_get] at hL ⊢
  intro i j x y hij hx hy
  by_cases hi : i = sl
  · subst hi
    rw [h.at_slot] at hx
    cases hx
    rw [h.others j (by omega)] at hy
    exact (hnew j y (by omega) hy).symm
  · by_cases hj : j = sl
    · subst hj
      rw [h.at_slot] at hy
      cases hy
      rw [h.others i hi] at hx
      exact hnew i x hi hx
    · rw [h.others i hi] at hx
      rw [h.others j hj] at hy
      exact hL i j x y hij hx hy

theorem written_find_new {α β : Type _} [DecidableEq β] (f : α → β) {L L' : List α} {sl : Nat}
    {nb : α} (h : Written L L' sl nb) (k : β) (hk : f nb = k)
    (hnew : ∀ (i : Nat) y, i ≠ sl → L[i]? = some y → f y ≠ k) :
    L'.find? (fun b => f b == k) = some nb := by
  apply find_eq_of _ _ sl nb h.at_slot (by simp [hk])
  intro i y hi hy
  rw [h.others i (by omega)] at hy
  simp [hnew i y (by omega) hy]

theorem written_find_other {α β : Type _} [DecidableEq β] (f : α → β) {L L' : List α}
    {sl : Nat} {nb : α} (h : Written L L' sl nb) (k : β) (hk : f nb ≠ k)
    (hold : ∀ y, L[sl]? = some y → f y ≠ k) :
    L'.find? (fun b => f b == k) = L.find? (fun b => f b == k) := by
  symm
  apply find_agree
  · intro i y hy hpy
    by_cases hi : i = sl
    · subst hi
      exact absurd (by simpa using hpy) (hold y hy)
    · rw [h.others i hi]
      exact hy
  · intro i y hy hpy
    by_cases hi : i = sl
    · subst hi
      rw [h.at_slot] at hy
      cases hy
      exact absurd (by simpa using hpy) hk
    · rw [← h.others i hi]
      exact hy

theorem written_find_gone {α β : Type _} [DecidableEq β] (f : α → β) {L L' : List α}
    {sl : Nat} {nb : α} (h : Written L L' sl nb) (k : β) (hk : f nb ≠ k)
    (hgone : ∀ (i : Nat) y, i ≠ sl → L[i]? = some y → f y ≠ k) :
    L'.find? (fun b => f b == k) = none := by
  apply find_none_of
  intro i y hy
  by_cases hi : i = sl
  · subst hi
    rw [h.at_slot] at hy
    cases hy
    simp [hk]
  · rw [h.others i hi] at hy
    simp [hgone i y hi hy]

/-! ## The rows after `commit` -/

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

theorem commit_written (s s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su) (sl : Usize)
    (nb : server.Binding)
    (hsl : sl.val < (viewB inst s).length)
    (hview : viewB inst s1 = (viewB inst s).set sl.val nb)
    (hle : sl.val ≤ s.bindings_len.val)
    (hlen : s1.bindings_len.val =
      (if sl.val = s.bindings_len.val then s.bindings_len.val + 1 else s.bindings_len.val)) :
    Written (rowsOf inst s) (rowsOf inst s1) sl.val nb := by
  have hv' : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s1.bindings =
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).set sl.val nb :=
    hview
  unfold rowsOf
  rw [hv', hlen]
  constructor
  · rw [List.getElem?_take]
    have : sl.val < (if sl.val = s.bindings_len.val then s.bindings_len.val + 1
        else s.bindings_len.val) := by split <;> omega
    rw [ite_eq_left this, List.getElem?_set_self hsl]
  · intro i hi
    rw [List.getElem?_take, List.getElem?_take, List.getElem?_set_ne (Ne.symm hi)]
    by_cases he : sl.val = s.bindings_len.val
    · rw [ite_eq_left he]
      by_cases hil : i < s.bindings_len.val
      · rw [ite_eq_left (by omega), ite_eq_left hil]
      · rw [ite_eq_right hil]
        by_cases hil' : i < s.bindings_len.val + 1
        · omega
        · rw [ite_eq_right hil']
    · rw [ite_eq_right he]

/-! ## The database after a commit -/

theorem commit_db (s s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (hI : Inv inst config s) (sl : Usize)
    (nb : server.Binding) (k : Dhcp.ClientKey)
    (hW : Written (rowsOf inst s) (rowsOf inst s1) sl.val nb)
    (hk : keyAt config.pools.val nb = k)
    (hnew : ∀ (i : Nat) y, i ≠ sl.val → (rowsOf inst s)[i]? = some y → keyAt config.pools.val y ≠ k)
    (hold : ∀ y, (rowsOf inst s)[sl.val]? = some y →
      keyAt config.pools.val y = k ∨ live y (nowOf s) = false) :
    (dbOf inst s1 config).binding k = some (bindingOf nb) ∧
    ∀ k', k' ≠ k → (dbOf inst s1 config).binding k' = (dbOf inst s config).binding k' ∨
      ((dbOf inst s config).active (nowOf s) k' = none ∧ (dbOf inst s1 config).binding k' = none) :=
          by
  have hpw := (pairwise_get _ _).1 hI.keys
  constructor
  · rw [db_binding, written_find_new (keyAt config.pools.val) hW k hk hnew]
    rfl
  · intro k' hk'
    by_cases hy : ∃ y, (rowsOf inst s)[sl.val]? = some y ∧ keyAt config.pools.val y = k'
    · obtain ⟨y, hy, hyk⟩ := hy
      have hlive : live y (nowOf s) = false := by
        rcases hold y hy with h | h
        · exact absurd (hyk.symm.trans h) hk'
        · exact h
      have hother : ∀ (i : Nat) z, i ≠ sl.val → (rowsOf inst s)[i]? = some z →
          keyAt config.pools.val z ≠ k' := by
        intro i z hi hz hzk
        rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
        · exact hpw i sl.val z y hlt hz hy (hzk.trans hyk.symm)
        · exact hpw sl.val i y z hgt hy hz (hyk.trans hzk.symm)
      have hb : (dbOf inst s config).binding k' = some (bindingOf y) := by
        rw [db_binding]
        rw [find_eq_of _ _ sl.val y hy (by simp [hyk]) (fun i z hi hz => by
          simp [hother i z (by omega) hz])]
        rfl
      right
      refine ⟨by rw [active_of _ k' y _ hb, hlive]; rfl, ?_⟩
      rw [db_binding, written_find_gone (keyAt config.pools.val) hW k'
        (fun h => hk' (hk.symm.trans h).symm) hother]
      rfl
    · left
      rw [db_binding, db_binding, written_find_other (keyAt config.pools.val) hW k'
        (fun h => hk' (hk.symm.trans h).symm) (fun y hy' hyk => hy ⟨y, hy', hyk⟩)]

/-- The invariant after a commit and the client's offers let go. -/
theorem commit_inv (s s2 : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (hI : Inv inst config s) (sl : Usize)
    (nb : server.Binding) (q : server.Offer → Bool)
    (hW : Written (rowsOf inst s) (rowsOf inst s2) sl.val nb)
    (hnow : s2.now_ms = s.now_ms) (hdecl : s2.declined = s.declined)
    (hdl : s2.declined_len = s.declined_len)
    (hj : s2.joined = s.joined) (hm : s2.declined_outside_max = s.declined_outside_max)
    (hheads : s2.heads = s.heads)
    (hblen : s2.bindings_len.val ≤ (viewB inst s2).length)
    (holen : s2.offers_len.val ≤ (viewO inst s2).length)
    (hoffers : offersOf inst s2 = (offersOf inst s).filter q)
    (hrow : RowOk config (nowOf s) nb)
    (hnew : ∀ (i : Nat) y, i ≠ sl.val → (rowsOf inst s)[i]? = some y →
      keyAt config.pools.val y ≠ keyAt config.pools.val nb)
    (hpg : PlacesGeom inst s2 config) (hpc : PlacesCounts inst s2 config) :
    Inv inst config s2 := by
  have hnowOf : nowOf s2 = nowOf s := by unfold nowOf; rw [hnow]
  refine DhcpServerInvFrame.inv_frame inst hI
    [.bindingsLen, .offersLen, .bindings, .offers, .places]
    (by
      intro p hp
      cases p with
      | nowMs => exact hnow
      | declinedLen => exact hdl
      | declinedOutsideMax => exact hm
      | heads => exact hheads
      | declined => exact hdecl
      | joined => exact hj
      | _ => exact absurd (by decide) hp)
    ?_
  intro f hf
  cases f with
  | blen => exact hblen
  | olen => exact holen
  | rows =>
    intro b hb
    rw [hnowOf]
    rcases written_mem hW b hb with h | h
    · subst h
      exact hrow
    · exact hI.rows b h
  | offers =>
    intro o ho
    rw [hoffers] at ho
    exact hI.offers o (List.mem_of_mem_filter ho)
  | keys => exact written_pairwise (keyAt config.pools.val) hW hI.keys hnew
  | offerAddrs =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rw [hoffers]
    exact hI.offerAddrs.filter q
  | placesGeom => exact hpg
  | placesCounts => exact hpc
  | _ => exact absurd hf (by decide)

/-! ## Letting go of offers -/

theorem same_leases (s s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (hb : s1.bindings = s.bindings) (hl : s1.bindings_len = s.bindings_len)
    (hd : s1.declined = s.declined)
    (hdl : s1.declined_len = s.declined_len) :
    (dbOf inst s config).sameLeases (dbOf inst s1 config) := by
  simp only [Dhcp.ServerDb.sameLeases, dbOf, hb, hl, hd, hdl, and_self]

theorem forget_inv (laws : Laws inst) (s s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (hI : Inv inst config s) (key : server.Key) (hk : key.length.val ≤ 255)
    (h : server.acknowledge.State.forget_offer inst s config key = ok s1) :
    Inv inst config s1 ∧ s1.now_ms = s.now_ms ∧ (dbOf inst s config).sameLeases
        (dbOf inst s1 config) := by
  have hf := forget_offer_spec inst laws s config hI.olen (fun o ho => (hI.offers o ho).key)
    hI.placesGeom hI.placesCounts key hk s1 h
  have hnow := hf.now_ms
  have hl := hf.bindings_len
  have hdl := hf.declined_len
  have hb := hf.bindings
  have hd := hf.declined
  have hj := hf.joined
  have hm := hf.outside_max
  have hhd := hf.heads
  have holen := hf.offers_len_le
  have hoffers := hf.offers_eq
  refine ⟨DhcpServerInvFrame.inv_frame inst hI
      [.offersLen, .offers, .places]
      (by
        intro p hp
        cases p with
        | nowMs => exact hnow
        | bindingsLen => exact hl
        | declinedLen => exact hdl
        | declinedOutsideMax => exact hm
        | heads => exact hhd
        | bindings => exact hb
        | declined => exact hd
        | joined => exact hj
        | _ => exact absurd (by decide) hp)
      (by
        intro f hf'
        cases f with
        | olen => exact holen
        | offers =>
          intro o ho
          rw [hoffers] at ho
          exact hI.offers o (List.mem_of_mem_filter ho)
        | offerAddrs =>
          dsimp only [DhcpServerInvFrame.Fld.holds]
          rw [hoffers]
          exact hI.offerAddrs.filter _
        | placesGeom => exact hf.places_geom
        | placesCounts => exact hf.places_counts
        | _ => exact absurd hf' (by decide)), hnow,
    same_leases inst s s1 config hb hl hd hdl⟩

end DhcpServerCommitR

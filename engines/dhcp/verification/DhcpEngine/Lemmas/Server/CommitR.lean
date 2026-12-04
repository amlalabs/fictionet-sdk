import DhcpEngine.Lemmas.Server.Request.B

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

variable {M B O D J : Type} (inst : server.Memory M B O D J)

theorem commit_written (s s1 : server.Server M B O D J) (sl : Usize) (nb : server.Binding)
    (hsl : sl.val < (viewB inst s).length)
    (hview : viewB inst s1 = (viewB inst s).set sl.val nb)
    (hle : sl.val ≤ s.bindings_len.val)
    (hlen : s1.bindings_len.val =
      (if sl.val = s.bindings_len.val then s.bindings_len.val + 1 else s.bindings_len.val)) :
    Written (rowsOf inst s) (rowsOf inst s1) sl.val nb := by
  have hv' : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s1.arenas.bindings =
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings).set sl.val nb :=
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

theorem commit_db (s s1 : server.Server M B O D J) (hI : Inv inst s.config s) (sl : Usize)
    (nb : server.Binding) (k : Dhcp.ClientKey)
    (hW : Written (rowsOf inst s) (rowsOf inst s1) sl.val nb) (hc : s1.config = s.config)
    (hk : keyAt s.config.pools.val nb = k)
    (hnew : ∀ (i : Nat) y, i ≠ sl.val → (rowsOf inst s)[i]? = some y → keyAt s.config.pools.val y ≠ k)
    (hold : ∀ y, (rowsOf inst s)[sl.val]? = some y →
      keyAt s.config.pools.val y = k ∨ live y (nowOf s) = false) :
    (dbOf inst s1).binding k = some (bindingOf nb) ∧
    ∀ k', k' ≠ k → (dbOf inst s1).binding k' = (dbOf inst s).binding k' ∨
      ((dbOf inst s).active (nowOf s) k' = none ∧ (dbOf inst s1).binding k' = none) := by
  have hpw := (pairwise_get _ _).1 hI.keys
  constructor
  · rw [db_binding, hc, written_find_new (keyAt s.config.pools.val) hW k hk hnew]
    rfl
  · intro k' hk'
    by_cases hy : ∃ y, (rowsOf inst s)[sl.val]? = some y ∧ keyAt s.config.pools.val y = k'
    · obtain ⟨y, hy, hyk⟩ := hy
      have hlive : live y (nowOf s) = false := by
        rcases hold y hy with h | h
        · exact absurd (hyk.symm.trans h) hk'
        · exact h
      have hother : ∀ (i : Nat) z, i ≠ sl.val → (rowsOf inst s)[i]? = some z →
          keyAt s.config.pools.val z ≠ k' := by
        intro i z hi hz hzk
        rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
        · exact hpw i sl.val z y hlt hz hy (hzk.trans hyk.symm)
        · exact hpw sl.val i y z hgt hy hz (hyk.trans hzk.symm)
      have hb : (dbOf inst s).binding k' = some (bindingOf y) := by
        rw [db_binding]
        rw [find_eq_of _ _ sl.val y hy (by simp [hyk]) (fun i z hi hz => by
          simp [hother i z (by omega) hz])]
        rfl
      right
      refine ⟨by rw [active_of _ k' y _ hb, hlive]; rfl, ?_⟩
      rw [db_binding, hc, written_find_gone (keyAt s.config.pools.val) hW k'
        (fun h => hk' (hk.symm.trans h).symm) hother]
      rfl
    · left
      rw [db_binding, db_binding, hc, written_find_other (keyAt s.config.pools.val) hW k'
        (fun h => hk' (hk.symm.trans h).symm) (fun y hy' hyk => hy ⟨y, hy', hyk⟩)]

/-- The invariant after a commit and the client's offers let go. -/
theorem commit_inv (s s2 : server.Server M B O D J) (hI : Inv inst s.config s) (sl : Usize)
    (nb : server.Binding) (q : server.Offer → Bool)
    (hW : Written (rowsOf inst s) (rowsOf inst s2) sl.val nb) (hc : s2.config = s.config)
    (hnow : s2.now_ms = s.now_ms) (hdecl : s2.arenas.declined = s.arenas.declined)
    (hdl : s2.declined_len = s.declined_len)
    (hj : s2.arenas.joined = s.arenas.joined) (hm : s2.declined_outside_max = s.declined_outside_max)
    (hblen : s2.bindings_len.val ≤ (viewB inst s2).length)
    (holen : s2.offers_len.val ≤ (viewO inst s2).length)
    (hoffers : offersOf inst s2 = (offersOf inst s).filter q)
    (hrow : RowOk s.config (nowOf s) nb)
    (hnew : ∀ (i : Nat) y, i ≠ sl.val → (rowsOf inst s)[i]? = some y →
      keyAt s.config.pools.val y ≠ keyAt s.config.pools.val nb) :
    Inv inst s.config s2 := by
  have hnowOf : nowOf s2 = nowOf s := by unfold nowOf; rw [hnow]
  have hdo : declinedOf inst s2 = declinedOf inst s := by
    unfold declinedOf
    rw [hdecl, hdl]
  refine {
    cfg := hc, sound := hI.sound, now := by rw [hnow]; exact hI.now,
    blen := hblen, olen := holen, dlen := by rw [hdecl, hdl]; exact hI.dlen,
    rows := ?_, offers := ?_, keys := ?_, offerAddrs := ?_, declAddrs := ?_, declTimes := ?_,
    joined := by rw [hj]; exact hI.joined,
    outsideMax := by rw [hm, hdecl]; exact hI.outsideMax,
    outsideRows := by rw [hdo, hm]; exact hI.outsideRows }
  · intro b hb
    rw [hnowOf]
    rcases written_mem hW b hb with h | h
    · subst h
      exact hrow
    · exact hI.rows b h
  · intro o ho
    rw [hoffers] at ho
    exact hI.offers o (List.mem_of_mem_filter ho)
  · exact written_pairwise (keyAt s.config.pools.val) hW hI.keys hnew
  · rw [hoffers]
    exact hI.offerAddrs.filter q
  · have : declinedOf inst s2 = declinedOf inst s := by
      unfold declinedOf
      rw [hdecl, hdl]
    rw [this]
    exact hI.declAddrs
  · have : declinedOf inst s2 = declinedOf inst s := by
      unfold declinedOf
      rw [hdecl, hdl]
    rw [this, hnowOf]
    exact hI.declTimes

/-! ## Letting go of offers -/

theorem same_leases (s s1 : server.Server M B O D J)
    (hb : s1.arenas.bindings = s.arenas.bindings) (hl : s1.bindings_len = s.bindings_len)
    (hc : s1.config = s.config) (hd : s1.arenas.declined = s.arenas.declined)
    (hdl : s1.declined_len = s.declined_len) :
    (dbOf inst s).sameLeases (dbOf inst s1) := by
  simp only [Dhcp.ServerDb.sameLeases, dbOf, hb, hl, hc, hd, hdl, and_self]

theorem forget_inv (laws : Laws inst) (s s1 : server.Server M B O D J)
    (hI : Inv inst s.config s) (key : server.Key)
    (h : server.acknowledge.Server.forget_offer inst s key = ok s1) :
    Inv inst s.config s1 ∧ s1.now_ms = s.now_ms ∧ (dbOf inst s).sameLeases (dbOf inst s1) := by
  have hf := forget_offer_spec inst laws s hI.olen key s1 h
  have hnow := hf.now_ms
  have hc := hf.config
  have hl := hf.bindings_len
  have hdl := hf.declined_len
  have hb := hf.bindings
  have hd := hf.declined
  have hj := hf.joined
  have hm := hf.outside_max
  have holen := hf.offers_len_le
  have hoffers := hf.offers_eq
  have hdo : declinedOf inst s1 = declinedOf inst s := by
    unfold declinedOf
    rw [hd, hdl]
  have hrows : rowsOf inst s1 = rowsOf inst s := by
    unfold rowsOf
    rw [hb, hl]
  have hnowOf : nowOf s1 = nowOf s := by unfold nowOf; rw [hnow]
  refine ⟨{
    cfg := hc, sound := hI.sound, now := by rw [hnow]; exact hI.now,
    blen := by rw [hb, hl]; exact hI.blen, olen := holen,
    dlen := by rw [hd, hdl]; exact hI.dlen,
    rows := ?_, offers := ?_, keys := ?_, offerAddrs := ?_, declAddrs := ?_, declTimes := ?_,
    joined := by rw [hj]; exact hI.joined,
    outsideMax := by rw [hm, hd]; exact hI.outsideMax,
    outsideRows := by rw [hdo, hm]; exact hI.outsideRows }, hnow,
    same_leases inst s s1 hb hl hc hd hdl⟩
  · rw [hrows, hnowOf]
    exact hI.rows
  · intro o ho
    rw [hoffers] at ho
    exact hI.offers o (List.mem_of_mem_filter ho)
  · rw [hrows]
    exact hI.keys
  · rw [hoffers]
    exact hI.offerAddrs.filter _
  · have : declinedOf inst s1 = declinedOf inst s := by
      unfold declinedOf
      rw [hd, hdl]
    rw [this]
    exact hI.declAddrs
  · have : declinedOf inst s1 = declinedOf inst s := by
      unfold declinedOf
      rw [hd, hdl]
    rw [this, hnowOf]
    exact hI.declTimes

end DhcpServerCommitR

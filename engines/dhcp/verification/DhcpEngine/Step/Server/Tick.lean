import DhcpEngine.Effect.Server.Sound
import DhcpEngine.Effect.Server.Table.DropDeclined
import DhcpEngine.Effect.Server.Table.DropOffers
import DhcpEngine.Effect.Server.Table.DropKeyOffers
import DhcpEngine.Lemmas.Server.Step
import DhcpEngine.Inv.Server.Frame

/-! # `tick` is a `ServerTickStep`

`Server::tick` (`engines/dhcp/src/server.rs`) moves the clock on, lets go of
the held offers whose hold has ended (`table::drop_offers`) and of the
declined addresses whose probation is over (`table::drop_declined`), and
keeps every binding. `tick_contract`: from an invariant state it keeps the
invariant and the clock's order, and makes a step `Dhcp.ServerTickStep`
(RFC 2131 sections 4.3.1 to 4.3.3) allows at the new clock. `tick_false`: a
refused tick changes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerSound DhcpServerDrop

namespace DhcpServerTick

variable {M B O D J : Type}

/-! ## Lists of rows with distinct addresses -/

theorem eq_of_pairwise_ne {α β : Type} (f : α → β) {l : List α}
    (hp : l.Pairwise (fun a b => f a ≠ f b)) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (h : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.1 hx with hx' | hx' <;> rcases List.mem_cons.1 hy with hy' | hy'
    · rw [hx', hy']
    · subst hx'; exact absurd h (hp.1 y hy')
    · subst hy'; exact absurd h.symm (hp.1 x hx')
    · exact ih hp.2 hx' hy'

theorem find?_unique {α : Type} {p : α → Bool} {l : List α} {x : α} (hx : x ∈ l)
    (hpx : p x = true) (hu : ∀ y ∈ l, p y = true → y = x) : l.find? p = some x := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    by_cases hz : p z = true
    · obtain rfl := hu z (by simp) hz
      simp [hpx]
    · have hz' : p z = false := by simpa using hz
      simp only [List.find?_cons, hz']
      have hx' : x ∈ zs := by
        rcases List.mem_cons.1 hx with h | h
        · subst h; exact absurd hpx hz
        · exact h
      exact ih hx' (fun y hy hpy => hu y (List.mem_cons_of_mem _ hy) hpy)

/-- In rows with distinct addresses, the row of an address is found. -/
theorem find?_address {α : Type} (addr : α → U32) {l : List α}
    (hp : l.Pairwise (fun a b => addr a ≠ addr b)) {x : α} (hx : x ∈ l) :
    l.find? (fun d => ip (addr d) == ip (addr x)) = some x :=
  find?_unique hx (by simp) (fun y hy hpy =>
    eq_of_pairwise_ne addr hp hy hx (ip_inj (by simpa using hpy)))

/-! ## What `tick` does -/

/-- `tick` either refuses, changing nothing, or moves the clock to `now`
and compacts the offers and the declined rows. -/
theorem tick_inv (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (ms : U64) (b : Bool) (s' : server.Server M B O D J)
    (h : server.Server.tick inst s ms = ok (b, s')) :
    (b = false ∧ s' = s) ∨
    (b = true ∧ ∃ (now : U64) (offs : Slice server.Offer) (back : Slice server.Offer → O)
      (offs' : Slice server.Offer) (k2 : Usize) (decl : Slice server.Declined)
      (back1 : Slice server.Declined → D) (decl' : Slice server.Declined) (i3 : U64) (k4 : Usize),
      now.val = s.now_ms.val + ms.val ∧ now.val ≤ 2 ^ 62 ∧ i3.val = now.val / 1000 ∧
      core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
        s.arenas.offers = ok (offs, back) ∧
      server.table.drop_offers offs s.offers_len now = ok (k2, offs') ∧
      core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst
        s.arenas.declined = ok (decl, back1) ∧
      server.table.drop_declined decl s.declined_len i3 s.config.decline_probation_s =
        ok (k4, decl') ∧
      s' = { s with
        now_ms := now
        offers_len := k2
        declined_len := k4
        arenas := { s.arenas with offers := back offs', declined := back1 decl' } }) := by
  unfold server.Server.tick at h
  rw [DhcpEngineClient.limit_eq, bind_ok] at h
  have hl : (4611686018427387904#u64).val = 2 ^ 62 := DhcpEngineClient.limit_val
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have he := UScalar.sub_equiv (4611686018427387904#u64) s.now_ms
  rw [hi1] at he
  simp only [Result.match.ok] at he
  obtain ⟨hle, hv, -⟩ := he
  split_ifs at h with hgt
  · left
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · right
    have hms : ms.val ≤ i1.val := val_le_of_not_lt hgt
    obtain ⟨now, hnow, h⟩ := bind_ok_inv h
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
      (U64.add_spec (x := s.now_ms) (y := ms) (by scalar_tac))
    rw [hz, Result.ok.injEq] at hnow
    subst hnow
    obtain ⟨⟨offs, back⟩, hof, h⟩ := bind_ok_inv h
    dsimp only at h
    obtain ⟨⟨k2, offs'⟩, hdo, h⟩ := bind_ok_inv h
    obtain ⟨⟨decl, back1⟩, hde, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (U64.div_spec z (y := 1000#u64) (by simp))
    rw [hy, Result.ok.injEq] at hi3
    subst hi3
    obtain ⟨⟨k4, decl'⟩, hdd, h⟩ := bind_ok_inv h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    refine ⟨h.1.symm, z, offs, ⟨back, offs', k2, ⟨decl, back1, decl', ⟨y, k4, hzv, ⟨by omega,
      by simpa using hyv, hof, ⟨hdo, hde, hdd, h.2.symm⟩⟩⟩⟩⟩⟩

/-- A refused tick changes nothing. -/
theorem tick_false (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (ms : U64) (s' : server.Server M B O D J)
    (h : server.Server.tick inst s ms = ok (false, s')) : s' = s := by
  rcases tick_inv inst s ms false s' h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · cases h

/-! ## The spec's view of the tables -/

theorem dbOf_binding (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (k : Dhcp.ClientKey) :
    (dbOf inst s).binding k =
      ((rowsOf inst s).find? (fun b => scopedOf s.config.pools.val b.pool b.key == k)).map
        bindingOf := rfl

theorem dbOf_unavailable (inst : server.Memory M B O D J)
    (s : server.Server M B O D J) (a : Dhcp.IPv4) :
    (dbOf inst s).unavailable a ↔ ∃ d ∈ declinedOf inst s, ip d.address = a := Iff.rfl

theorem dbOf_declinedAt (inst : server.Memory M B O D J)
    (s : server.Server M B O D J) (a : Dhcp.IPv4) :
    (dbOf inst s).declinedAt a =
      ((declinedOf inst s).find? (fun d => ip d.address == a)).map (fun d => d.at_s.val) := rfl

theorem dbOf_offered (inst : server.Memory M B O D J)
    (s : server.Server M B O D J) (a : Dhcp.IPv4) :
    (dbOf inst s).offered a =
      ((offersOf inst s).find? (fun o => ip o.address == a)).map
        (fun o => scopedOf s.config.pools.val o.pool o.key) := rfl

/-- A row the server writes stays one as the clock moves on. -/
theorem RowOk.mono {config : server.config.Config} {now now' : Nat} {b : server.Binding}
    (h : RowOk config now b) (hle : now ≤ now') : RowOk config now' b where
  pool := h.pool
  key := h.key
  count := h.count
  entries := h.entries
  codes := h.codes
  expiry := fun t ht => by have := h.expiry t ht; omega
  vendor := h.vendor

/-! ## The contract -/

theorem tick_contract (inst : server.Memory M B O D J) : TickContract inst := by
  intro config s ms s' laws hinv h
  have hcfg := hinv.cfg
  subst hcfg
  rcases tick_inv inst s ms true s' h with ⟨hb, -⟩ | ⟨-, now, offs, ⟨back, offs', k2, ⟨decl, back1,
      decl', ⟨i3, k4, hnow, ⟨hlim, hi3, hof, ⟨hdo, hde, hdd, rfl⟩⟩⟩⟩⟩⟩
  · cases hb
  -- the offers, before and after
  obtain ⟨so, bo, hro, ⟨hmo, hbo⟩⟩ := laws.offers s.arenas.offers
  rw [hmo, Result.ok.injEq, Prod.mk.injEq] at hof
  obtain ⟨rfl, rfl⟩ := hof
  have hvo := viewOf_of _ _ _ hro
  obtain ⟨k', rows', hspec, ⟨hl', hk', htake⟩⟩ :=
    drop_offers_spec so s.offers_len now (by rw [← hvo]; exact hinv.olen)
  rw [hspec, Result.ok.injEq, Prod.mk.injEq] at hdo
  obtain ⟨rfl, rfl⟩ := hdo
  have hvo' := viewOf_of _ _ _ (hbo rows' hl')
  -- the declined rows, before and after
  obtain ⟨sd, bd, hrd, ⟨hmd, hbd⟩⟩ := laws.declined s.arenas.declined
  rw [hmd, Result.ok.injEq, Prod.mk.injEq] at hde
  obtain ⟨rfl, rfl⟩ := hde
  have hvd := viewOf_of _ _ _ hrd
  obtain ⟨hdl', hdk', hdtake⟩ :=
    drop_declined_spec sd s.declined_len i3 s.config.decline_probation_s
      (by rw [← hvd]; exact hinv.dlen) k4 decl' hdd
  have hvd' := viewOf_of _ _ _ (hbd decl' hdl')
  set s' : server.Server M B O D J := { s with
    now_ms := now
    offers_len := k'
    declined_len := k4
    arenas := { s.arenas with offers := bo rows', declined := bd decl' } } with hs'
  have hoff : offersOf inst s' = (offersOf inst s).filter (offerHeld now) := by
    simp only [offersOf, hs', hvo', hvo]
    exact htake
  have hdec : declinedOf inst s' =
      (declinedOf inst s).filter (declinedKept i3 s.config.decline_probation_s) := by
    simp only [declinedOf, hs', hvd', hvd]
    exact hdtake
  have hnow' : nowOf s' = i3.val := by simp only [nowOf, hs', hi3]
  have hmono : nowOf s ≤ nowOf s' := by
    rw [hnow']; simp only [nowOf, hi3, hnow]; exact Nat.div_le_div_right (by omega)
  have hbind : (dbOf inst s').binding = (dbOf inst s).binding := rfl
  have hdpair : (declinedOf inst s).Pairwise (fun a b => a.address ≠ b.address) := hinv.declAddrs
  have hdpair' : (declinedOf inst s').Pairwise (fun a b => a.address ≠ b.address) := by
    rw [hdec]; exact hdpair.sublist List.filter_sublist
  have hopair : (offersOf inst s).Pairwise (fun a b => a.address ≠ b.address) := hinv.offerAddrs
  have hopair' : (offersOf inst s').Pairwise (fun a b => a.address ≠ b.address) := by
    rw [hoff]; exact hopair.sublist List.filter_sublist
  refine ⟨DhcpServerInvFrame.inv_frame inst hinv
      [.nowMs, .offersLen, .declinedLen, .arenasOffers, .arenasDeclined]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
      (by
        intro f hf
        cases f with
        | now =>
          dsimp only [DhcpServerInvFrame.Fld.holds]
          simp only [hs']; omega
        | olen =>
          dsimp only [DhcpServerInvFrame.Fld.holds]
          simp only [hs', hvo']; rw [hl', ← hvo]; have := hinv.olen; omega
        | dlen =>
          dsimp only [DhcpServerInvFrame.Fld.holds]
          simp only [hs', hvd']; rw [hdl', ← hvd]; have := hinv.dlen; omega
        | rows =>
          intro b hb
          exact RowOk.mono (hinv.rows b hb) hmono
        | offers =>
          intro o ho
          rw [hoff] at ho
          exact hinv.offers o (List.mem_of_mem_filter ho)
        | offerAddrs => exact hopair'
        | declAddrs => exact hdpair'
        | declTimes =>
          intro d hd
          rw [hdec] at hd
          exact (hinv.declTimes d (List.mem_of_mem_filter hd)).trans hmono
        | outsideMax =>
          dsimp only [DhcpServerInvFrame.Fld.holds]
          simp only [hs', hvd']; rw [hdl', ← hvd]; exact hinv.outsideMax
        | outsideRows =>
          dsimp only [DhcpServerInvFrame.Fld.holds]
          rw [hdec]
          exact le_trans List.filter_sublist.countP_le hinv.outsideRows
        | _ => exact absurd hf (by decide)), hmono, ?step, ?sub⟩
  case sub =>
    intro o ho
    rw [hoff] at ho
    exact List.mem_of_mem_filter ho
  unfold Dhcp.ServerTickStep
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  -- `ServerTickStep`: live bindings kept
  · intro k b hb
    rw [hbind]
    unfold Dhcp.ServerDb.active at hb
    split at hb
    · rename_i b0 hk
      rw [hk]
      split_ifs at hb; exact hb
    · cases hb
  · intro k _
    left
    rw [hbind]
  -- unavailable addresses only cleared
  · intro a ⟨d, hd, hda⟩
    change d ∈ declinedOf inst s' at hd
    rw [hdec] at hd
    exact ⟨d, List.mem_of_mem_filter hd, hda⟩
  -- cleared only after the probation
  · intro a ⟨d, hd, hda⟩ hnot
    change d ∈ declinedOf inst s at hd
    have hkept : declinedKept i3 s.config.decline_probation_s d = false := by
      by_contra hk
      have hk' : declinedKept i3 s.config.decline_probation_s d = true := by simpa using hk
      exact hnot ⟨d, by show d ∈ declinedOf inst s'; rw [hdec]; exact List.mem_filter.2 ⟨hd, hk'⟩,
        hda⟩
    unfold declinedKept declinedOver at hkept
    cases hp : s.config.decline_probation_s with
    | none => rw [hp] at hkept; simp at hkept
    | some q =>
      rw [hp] at hkept
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hkept
      refine ⟨q.val, d.at_s.val, by simp [specCfg, hp], ⟨?_, by rw [hnow']; omega⟩⟩
      rw [dbOf_declinedAt, ← hda, find?_address (fun d => d.address) hdpair hd]
      rfl
  -- a kept mark keeps its moment
  · intro a ⟨d, hd, hda⟩
    change d ∈ declinedOf inst s' at hd
    rw [dbOf_declinedAt, dbOf_declinedAt, ← hda, find?_address (fun d => d.address) hdpair' hd]
    rw [hdec] at hd
    rw [find?_address (fun d => d.address) hdpair (List.mem_of_mem_filter hd)]
  -- a cleared mark has no moment
  · intro a hnot
    rw [dbOf_declinedAt]
    have : (declinedOf inst s').find? (fun d => ip d.address == a) = none := by
      rw [List.find?_eq_none]
      intro d hd hp
      exact hnot ⟨d, hd, by simpa using hp⟩
    rw [this]
    rfl
  -- offers kept or let go
  · intro a
    cases hf : (offersOf inst s').find? (fun o => ip o.address == a) with
    | none =>
      right
      rw [dbOf_offered, hf]
      rfl
    | some o =>
      left
      have hmem := List.mem_of_find?_eq_some hf
      have hpa : ip o.address = a := by simpa using List.find?_some hf
      rw [dbOf_offered, dbOf_offered, hf]
      rw [hoff] at hmem
      rw [← hpa, find?_address (fun o => o.address) hopair (List.mem_of_mem_filter hmem)]

end DhcpServerTick

import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Server.Table.DropDeclined
import DhcpEngine.Effect.Server.Table.DropOffers
import DhcpEngine.Effect.Server.Table.DropKeyOffers
import DhcpEngine.Lemmas.Server.Step
import DhcpEngine.Inv.Server.Frame
import DhcpEngine.Effect.Server.Top.Tick
import DhcpEngine.Lemmas.Server.Places.Inv

/-! # `tick` is a `ServerTickStep`

`Server::tick` (`crates/engines/dhcp/src/server.rs`) moves the clock on, lets go of
the held offers whose hold has ended (`table::drop_offers`) and of the
declined addresses whose probation is over (`table::drop_declined`), and
keeps every binding. `tick_contract`: from an invariant state it keeps the
invariant, moves the clock on by the time that passed, and makes a step `Dhcp.ServerTickStep`
(RFC 2131 sections 4.3.1 to 4.3.3) allows at the new clock. `tick_false`: a
refused tick changes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerSound DhcpServerDrop

open DhcpEffect.Server
open DhcpAddress (num)

namespace DhcpServerTick

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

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
theorem find?_address {α : Type} (addr : α → core.net.ip_addr.Ipv4Addr) {l : List α}
    (hp : l.Pairwise (fun a b => addr a ≠ addr b)) {x : α} (hx : x ∈ l) :
    l.find? (fun d => ip (num (addr d)) == ip (num (addr x))) = some x :=
  find?_unique hx (by simp) (fun y hy hpy =>
    eq_of_pairwise_ne addr hp hy hx (DhcpAddress.num_inj.mp (ip_inj (by simpa using hpy))))

/-! ## What `tick` does -/

/-- A refused tick changes nothing. -/
theorem tick_false (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (ms : U64) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (h : server.State.tick inst s config ms = ok (false, s')) : s' = s := by
  cases (tick_effect inst s config ms false s').mp h with
  | late => rfl

/-! ## The spec's view of the tables -/

theorem dbOf_binding (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (k : Dhcp.ClientKey) :
    (dbOf inst s config).binding k =
      ((rowsOf inst s).find? (fun b => scopedOf config.pools.val b.pool b.key == k)).map
        bindingOf := rfl

theorem dbOf_unavailable (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (a : Dhcp.IPv4) :
    (dbOf inst s config).unavailable a ↔ ∃ d ∈ declinedOf inst s, ip (num d.address) = a := Iff.rfl

theorem dbOf_declinedAt (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (a : Dhcp.IPv4) :
    (dbOf inst s config).declinedAt a =
      ((declinedOf inst s).find? (fun d => ip (num d.address) == a)).map
        (fun d => d.at_s.val) := rfl

theorem dbOf_offered (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (a : Dhcp.IPv4) :
    (dbOf inst s config).offered a =
      ((offersOf inst s).find? (fun o => ip (num o.address) == a)).map
        (fun o => scopedOf config.pools.val o.pool o.key) := rfl

/-- A row the server writes stays one as the clock moves on. -/
theorem RowOk.mono {config : server.config.Config} {now now' : Nat} {b : server.Binding}
    (h : RowOk config now b) (hle : now ≤ now') : RowOk config now' b where
  pool := h.pool
  key := h.key
  hardware := h.hardware
  count := h.count
  entries := h.entries
  codes := h.codes
  expiry := fun t ht => by have := h.expiry t ht; omega
  vendor := h.vendor

/-! ## The contract -/

theorem tick_contract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : TickContract inst :=
    by
  intro config s ms s' laws hinv h
  cases (tick_effect inst s config ms true s').mp h with
  | @moves _ bef now i3 s1 s2 s3 offs offs' back k2 decl decl' back1 k4
      room within hbef clock hsec hue huo hof hdo hup hde hdd =>
    ?_
  obtain ⟨hnow, hlim⟩ := now_val room within clock
  have hi3 := seconds_val hsec
  have hbefv := seconds_val hbef
  have hle_s : bef.val ≤ i3.val := by
    rw [hbefv, hi3, hnow]; exact Nat.div_le_div_right (by omega)
  -- step 1: `unmark_expired`
  obtain ⟨p1, hue', hgeom1, hcnt1⟩ :=
    DhcpServerPlacesInv.unmark_expired_inv inst laws s config bef now i3
      (by simpa [nowOf] using hbefv) hi3 hle_s hinv.blen hinv.placesGeom hinv.placesCounts
  rw [hue'] at hue
  have hs1 := DhcpServerEffect.ok_inj hue.symm
  subst hs1
  -- step 2: `unmark_ended_offers`
  obtain ⟨p2, huo', hgeom2, hcnt2⟩ :=
    DhcpServerPlacesInv.unmark_ended_offers_inv inst laws
      { s with now_ms := now, places := p1 } config now
      hinv.olen hgeom1 hcnt1
  rw [huo'] at huo
  have hs2 := DhcpServerEffect.ok_inj huo.symm
  subst hs2
  -- the offers, before and after
  obtain ⟨so, bo, hro, ⟨hmo, hbo⟩⟩ := laws.offers s.offers
  rw [hmo, Result.ok.injEq, Prod.mk.injEq] at hof
  obtain ⟨rfl, rfl⟩ := hof
  have hvo := viewOf_of _ _ _ hro
  obtain ⟨k', rows', hspec, ⟨hl', hk', htake⟩⟩ :=
    drop_offers_spec so s.offers_len now (by rw [← hvo]; exact hinv.olen)
  rw [hspec, Result.ok.injEq, Prod.mk.injEq] at hdo
  obtain ⟨rfl, rfl⟩ := hdo
  have hvo' := viewOf_of _ _ _ (hbo rows' hl')
  -- step 3: `unmark_probation_over`
  obtain ⟨p3, hup', hgeom3, hcnt3⟩ :=
    DhcpServerPlacesInv.unmark_probation_over_inv inst laws
      { s with
        now_ms := now
        offers_len := k'
        offers := bo rows', places := p2 } config i3
      config.rules.decline_probation_s hinv.dlen
      (fun d hd => (hinv.declTimes d hd).trans (by rw [nowOf, ← hbefv]; exact hle_s))
      ⟨hgeom2.sum, hgeom2.len, hgeom2.links⟩ ⟨hcnt2.recorded, hcnt2.live⟩
  rw [hup'] at hup
  have hs3 := DhcpServerEffect.ok_inj hup.symm
  subst hs3
  -- the declined rows, before and after
  obtain ⟨sd, bd, hrd, ⟨hmd, hbd⟩⟩ := laws.declined s.declined
  rw [hmd, Result.ok.injEq, Prod.mk.injEq] at hde
  obtain ⟨rfl, rfl⟩ := hde
  have hvd := viewOf_of _ _ _ hrd
  obtain ⟨hdl', hdk', hdtake⟩ :=
    drop_declined_spec sd s.declined_len i3 config.rules.decline_probation_s
      (by rw [← hvd]; exact hinv.dlen) k4 decl' hdd
  have hvd' := viewOf_of _ _ _ (hbd decl' hdl')
  set s' : server.State M B O D Pl J Po Va Pa Cl Cs Su := { s with
    now_ms := now
    offers_len := k'
    declined_len := k4
    offers := bo rows', declined := bd decl', places := p3 } with hs'
  have hoff : offersOf inst s' = (offersOf inst s).filter (offerHeld now) := by
    simp only [offersOf, hs', hvo', hvo]
    exact htake
  have hdec : declinedOf inst s' =
      (declinedOf inst s).filter (declinedKept i3 config.rules.decline_probation_s) := by
    simp only [declinedOf, hs', hvd', hvd]
    exact hdtake
  have hnow' : nowOf s' = i3.val := by simp only [nowOf, hs', hi3]
  have hmono : nowOf s ≤ nowOf s' := by
    rw [hnow']; simp only [nowOf, hi3, hnow]; exact Nat.div_le_div_right (by omega)
  have hbind : (dbOf inst s' config).binding = (dbOf inst s config).binding := rfl
  have hdpair : (declinedOf inst s).Pairwise (fun a b => a.address ≠ b.address) := hinv.declAddrs
  have hdpair' : (declinedOf inst s').Pairwise (fun a b => a.address ≠ b.address) := by
    rw [hdec]; exact hdpair.sublist List.filter_sublist
  have hopair : (offersOf inst s).Pairwise (fun a b => a.address ≠ b.address) := hinv.offerAddrs
  have hopair' : (offersOf inst s').Pairwise (fun a b => a.address ≠ b.address) := by
    rw [hoff]; exact hopair.sublist List.filter_sublist
  refine ⟨DhcpServerInvFrame.inv_frame inst hinv
      [.nowMs, .offersLen, .declinedLen, .offers, .declined, .places]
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
        | placesGeom => exact ⟨hgeom3.sum, hgeom3.len, hgeom3.links⟩
        | placesCounts => exact ⟨hcnt3.recorded, hcnt3.live⟩
        | _ => exact absurd hf (by decide)), hnow, ?step, ?sub⟩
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
    have hkept : declinedKept i3 config.rules.decline_probation_s d = false := by
      by_contra hk
      have hk' : declinedKept i3 config.rules.decline_probation_s d = true := by simpa using hk
      exact hnot ⟨d, by show d ∈ declinedOf inst s'; rw [hdec]; exact List.mem_filter.2 ⟨hd, hk'⟩,
        hda⟩
    unfold declinedKept declinedOver at hkept
    cases hp : config.rules.decline_probation_s with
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
    have : (declinedOf inst s').find? (fun d => ip (num d.address) == a) = none := by
      rw [List.find?_eq_none]
      intro d hd hp
      exact hnot ⟨d, hd, by simpa using hp⟩
    rw [this]
    rfl
  -- offers kept or let go
  · intro a
    cases hf : (offersOf inst s').find? (fun o => ip (num o.address) == a) with
    | none =>
      right
      rw [dbOf_offered, hf]
      rfl
    | some o =>
      left
      have hmem := List.mem_of_find?_eq_some hf
      have hpa : ip (num o.address) = a := by simpa using List.find?_some hf
      rw [dbOf_offered, dbOf_offered, hf]
      rw [hoff] at hmem
      rw [← hpa, find?_address (fun o => o.address) hopair (List.mem_of_mem_filter hmem)]

end DhcpServerTick

import RouterProofs.Contained.Link.PlacesOwedRing
import RouterProofs.Top.GlueSettleApply
import LinkLayer.Effect.Elapsed
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.FinishApply6
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Nd.SetDest
import LinkLayer.Effect.Wrap
import LinkLayer.Effect.WrapResolved

/-! # IPv6 NUD cache preservation across `discovery::Link::sending6` on router `Places`

Proves `places_sending6_preserves`: calling `discovery::Link::sending6` on an
Ethernet `Places` link preserves static/IPv4 fields, `nd.own`, `nd_failed_not_stale`,
and `nd.Nd.resolved` containment. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-- Fields and NUD cache properties preserved by `discovery::Link::sending6`. -/
structure PlacesSending6Keeps (now : U64) (address : U128) (s s' : PLink) : Prop where
  cfg : s'.medium = s.medium ∧ s'.address = s.address ∧ s'.device_mtu = s.device_mtu ∧
    s'.nd.link_mtu = s.nd.link_mtu ∧ s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len
  own_cfg : s'.addresses = s.addresses ∧ s'.addresses_len = s.addresses_len ∧
    s'.unreachable_ms = s.unreachable_ms ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    s'.receive_limit = s.receive_limit
  owed_pres : ∀ {R : Type} {p : Nat} {v : View R},
    (∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
      nd.Nd.resolved Effect.Places.placesMem s.nd (core.num.U128.from_be_bytes a) = ok (some mac) →
      BroadcastFreeReaches p v a.val mac.val) →
    PlacesOwedInv p v s → PlacesOwedInv p v s'
  v4 : s'.neighbours = s.neighbours ∧ s'.neighbours_used = s.neighbours_used ∧
    s'.neighbour_hint = s.neighbour_hint ∧
    s'.ipv4_broadcasts = s.ipv4_broadcasts ∧ s'.broadcasts_len = s.broadcasts_len ∧ s'.now = s.now
  owed_up : s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len
  nd_failed_not_stale :
    (∀ n ∈ s.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale) →
    (∀ n ∈ s'.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale)
  resolved_sub : ∀ a mac,
    nd.Nd.resolved Effect.Places.placesMem s'.nd a = ok (some mac) →
    nd.Nd.resolved Effect.Places.placesMem s.nd a = ok (some mac)
  cache_step : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 →
    n ∈ s.nd.cache.val ∨
      ((∃ old ∈ s.nd.cache.val, old.address = n.address ∧ old.failed = false) ∧ n.failed = false ∧ n.want_ns = .Nothing ∧
        (n.entry.reach = .Stale ∨ (n.entry.reach = .Delay ∧ n.address = address)))
  live_pres : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach ≠ .Incomplete →
    ∃ n' ∈ s'.nd.cache.val, n'.address = n.address ∧ n'.failed = false ∧ n'.entry.reach ≠ .Incomplete
  delay_dl : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 → n.entry.reach = .Delay →
    n ∈ s.nd.cache.val ∨
      discovery.active_at (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS) = ok n.deadline
  asked6_pres : ∀ (addr : U128) (t : Nat), addr ≠ 0#u128 →
    ((∃ n ∈ s.nd.cache.val, n.address = addr ∧ n.address ≠ 0#u128 ∧
        ∃ ta, n.ns_spaced_from = .At ta ∧ t ≤ ta.val) ∨
      ((∀ n ∈ s.nd.cache.val, n.address ≠ addr) ∧
        ∃ ta, LinkLayerState.lastAsked s.nd.ns_unheld (LinkLayerState.ip6Of addr) = .At ta ∧ t ≤ ta.val)) →
    ((∃ n ∈ s'.nd.cache.val, n.address = addr ∧ n.address ≠ 0#u128 ∧
        ∃ ta, n.ns_spaced_from = .At ta ∧ t ≤ ta.val) ∨
      ((∀ n ∈ s'.nd.cache.val, n.address ≠ addr) ∧
        ∃ ta, LinkLayerState.lastAsked s'.nd.ns_unheld (LinkLayerState.ip6Of addr) = .At ta ∧ t ≤ ta.val))
  asked6_le_now :
    ((∀ n ∈ s.nd.cache.val, ∀ t, n.ns_spaced_from = .At t → t.val ≤ s.now.val) ∧
      LinkLayerState.NotAfter s.nd.ns_unheld s.now.val) →
    ((∀ n ∈ s'.nd.cache.val, ∀ t, n.ns_spaced_from = .At t → t.val ≤ s'.now.val) ∧
      LinkLayerState.NotAfter s'.nd.ns_unheld s'.now.val)

private theorem PlacesSending6Keeps.refl (now : U64) (address : U128) (s : PLink) : PlacesSending6Keeps now address s s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ ho => ho, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl⟩, id, fun _ _ hr => hr, fun _ hn _ => Or.inl hn,
   fun n hn _ hf hne => ⟨n, hn, rfl, hf, hne⟩, fun _ hn _ _ => Or.inl hn, fun _ _ _ h => h, id⟩

private theorem PlacesSending6Keeps.trans {now : U64} {address : U128} {s1 s2 s3 : PLink}
    (h12 : PlacesSending6Keeps now address s1 s2) (h23 : PlacesSending6Keeps now address s2 s3) :
    PlacesSending6Keeps now address s1 s3 :=
  ⟨⟨h23.cfg.1.trans h12.cfg.1, h23.cfg.2.1.trans h12.cfg.2.1, h23.cfg.2.2.1.trans h12.cfg.2.2.1,
    h23.cfg.2.2.2.1.trans h12.cfg.2.2.2.1, h23.cfg.2.2.2.2.1.trans h12.cfg.2.2.2.2.1,
    h23.cfg.2.2.2.2.2.trans h12.cfg.2.2.2.2.2⟩,
   ⟨h23.own_cfg.1.trans h12.own_cfg.1, h23.own_cfg.2.1.trans h12.own_cfg.2.1,
    h23.own_cfg.2.2.1.trans h12.own_cfg.2.2.1, h23.own_cfg.2.2.2.1.trans h12.own_cfg.2.2.2.1,
    h23.own_cfg.2.2.2.2.trans h12.own_cfg.2.2.2.2⟩,
   fun hr1 ho1 => h23.owed_pres (fun a mac hr2 => hr1 a mac (h12.resolved_sub _ mac hr2)) (h12.owed_pres hr1 ho1),
   ⟨h23.v4.1.trans h12.v4.1, h23.v4.2.1.trans h12.v4.2.1, h23.v4.2.2.1.trans h12.v4.2.2.1,
    h23.v4.2.2.2.1.trans h12.v4.2.2.2.1, h23.v4.2.2.2.2.1.trans h12.v4.2.2.2.2.1,
    h23.v4.2.2.2.2.2.trans h12.v4.2.2.2.2.2⟩,
   ⟨h23.owed_up.1.trans h12.owed_up.1, h23.owed_up.2.1.trans h12.owed_up.2.1, h23.owed_up.2.2.trans h12.owed_up.2.2⟩,
   fun hns => h23.nd_failed_not_stale (h12.nd_failed_not_stale hns),
   fun a mac hr => h12.resolved_sub a mac (h23.resolved_sub a mac hr),
   fun n hn ha => (h23.cache_step n hn ha).elim (fun hn2 => h12.cache_step n hn2 ha)
     (fun ⟨⟨old, hold, haeq, hof⟩, rest⟩ => (h12.cache_step old hold (haeq.symm ▸ ha)).elim
       (fun h1 => Or.inr ⟨⟨old, h1, haeq, hof⟩, rest⟩)
       (fun ⟨⟨old0, hold0, haeq0, hof0⟩, _⟩ => Or.inr ⟨⟨old0, hold0, haeq0.trans haeq, hof0⟩, rest⟩)),
   fun n hn hnz hf hne =>
     let ⟨n2, hn2, ha2, hf2, hne2⟩ := h12.live_pres n hn hnz hf hne
     let ⟨n3, hn3, ha3, hf3, hne3⟩ := h23.live_pres n2 hn2 (ha2.symm ▸ hnz) hf2 hne2
     ⟨n3, hn3, ha3.trans ha2, hf3, hne3⟩,
   fun n hn hnz hd => (h23.delay_dl n hn hnz hd).elim (fun hn2 => h12.delay_dl n hn2 hnz hd) Or.inr,
   fun addr t hnz h => h23.asked6_pres addr t hnz (h12.asked6_pres addr t hnz h),
   fun h => h23.asked6_le_now (h12.asked6_le_now h)⟩

private theorem PlacesSending6Keeps.of_nd_only {now : U64} {address : U128} {s s' : PLink}
    (hfr : s' =
      { s with
        nd :=
          { s.nd with
            cache := s'.nd.cache, dests := s'.nd.dests,
            dest_next := s'.nd.dest_next, ns_unheld := s'.nd.ns_unheld } })
    (hns : (∀ n ∈ s.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale) →
      (∀ n ∈ s'.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale))
    (hres : ∀ a mac, nd.Nd.resolved Effect.Places.placesMem s'.nd a = ok (some mac) →
      nd.Nd.resolved Effect.Places.placesMem s.nd a = ok (some mac))
    (hcs : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 →
      n ∈ s.nd.cache.val ∨
        ((∃ old ∈ s.nd.cache.val, old.address = n.address ∧ old.failed = false) ∧ n.failed = false ∧ n.want_ns = .Nothing ∧
          (n.entry.reach = .Stale ∨ (n.entry.reach = .Delay ∧ n.address = address))))
    (hlive : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach ≠ .Incomplete →
      ∃ n' ∈ s'.nd.cache.val, n'.address = n.address ∧ n'.failed = false ∧ n'.entry.reach ≠ .Incomplete)
    (hdl : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 → n.entry.reach = .Delay →
      n ∈ s.nd.cache.val ∨
        discovery.active_at (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS) = ok n.deadline)
    (hask : ∀ (addr : U128) (t : Nat), addr ≠ 0#u128 →
      ((∃ n ∈ s.nd.cache.val, n.address = addr ∧ n.address ≠ 0#u128 ∧
          ∃ ta, n.ns_spaced_from = .At ta ∧ t ≤ ta.val) ∨
        ((∀ n ∈ s.nd.cache.val, n.address ≠ addr) ∧
          ∃ ta, LinkLayerState.lastAsked s.nd.ns_unheld (LinkLayerState.ip6Of addr) = .At ta ∧ t ≤ ta.val)) →
      ((∃ n ∈ s'.nd.cache.val, n.address = addr ∧ n.address ≠ 0#u128 ∧
          ∃ ta, n.ns_spaced_from = .At ta ∧ t ≤ ta.val) ∨
        ((∀ n ∈ s'.nd.cache.val, n.address ≠ addr) ∧
          ∃ ta, LinkLayerState.lastAsked s'.nd.ns_unheld (LinkLayerState.ip6Of addr) = .At ta ∧ t ≤ ta.val)))
    (hle : ((∀ n ∈ s.nd.cache.val, ∀ t, n.ns_spaced_from = .At t → t.val ≤ s.now.val) ∧
        LinkLayerState.NotAfter s.nd.ns_unheld s.now.val) →
      ((∀ n ∈ s'.nd.cache.val, ∀ t, n.ns_spaced_from = .At t → t.val ≤ s'.now.val) ∧
        LinkLayerState.NotAfter s'.nd.ns_unheld s'.now.val)) :
    PlacesSending6Keeps now address s s' :=
  ⟨⟨by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr]⟩,
   ⟨by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr]⟩,
   fun _ ho => by unfold PlacesOwedInv owedList at ho ⊢; rw [show s'.owed = s.owed by rw [hfr], show s'.owed_start = s.owed_start by rw [hfr], show s'.owed_len = s.owed_len by rw [hfr]]; exact ho,
   ⟨by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr]⟩,
   ⟨by rw [hfr], by rw [hfr], by rw [hfr]⟩, hns, hres, hcs, hlive, hdl, hask, hle⟩

theorem places_nd_resolved_of_single_update {s s' : PLink}
    (hextra : Top.ExtraSettleInv s) {at_ : Usize} {row row' : nd.Neighbour6}
    (hat : at_.val < 8) (hget : s.nd.cache.val[at_.val]? = some row)
    (hupd : s'.nd.cache.val = s.nd.cache.val.set at_.val row')
    (hcase : row' = nd.NO_NEIGHBOUR6 ∨
      (row'.address = row.address ∧ row'.entry.link = row.entry.link ∧
        row.failed = false ∧ row.entry.reach ≠ .Incomplete))
    (a : U128) (mac : Std.Array U8 6#usize)
    (hres' : nd.Nd.resolved Effect.Places.placesMem s'.nd a = ok (some mac)) :
    nd.Nd.resolved Effect.Places.placesMem s.nd a = ok (some mac) := by
  unfold nd.Nd.resolved at hres' ⊢
  obtain ⟨o, hent', hres'⟩ := Library.bind_ok_inv hres'
  cases o with
  | none => cases Library.ok_inj hres'
  | some en =>
    dsimp only at hres'
    have hen_ne : en.reach ≠ .Incomplete ∧ en.link = mac := by
      cases hrc : en.reach <;> rw [hrc, Std.bind_ok] at hres'
      · rw [ite_eq_left rfl] at hres'; cases Library.ok_inj hres'
      all_goals (rw [ite_eq_right Bool.false_ne_true] at hres'; exact ⟨by simp, Option.some.inj (Library.ok_inj hres')⟩)
    unfold nd.Nd.entry at hent'
    obtain ⟨idx, hpl', hent'⟩ := Library.bind_ok_inv hent'
    obtain ⟨sl', hsl', hent'⟩ := Library.bind_ok_inv hent'
    change Array.Insts.CoreConvertAsRefSlice.as_ref s'.nd.cache = ok sl' at hsl'
    rw [LinkLayerState.array_as_ref_eq] at hsl'; obtain rfl := Library.ok_inj hsl'
    dsimp only at hent'
    rw [show Slice.len s'.nd.cache.to_slice = 8#usize from
      UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s'.nd.cache.property])] at hent'
    by_cases hidx8 : idx = 8#usize
    · rw [ite_eq_left hidx8] at hent'; cases Library.ok_inj hent'
    · rw [ite_eq_right hidx8] at hent'
      obtain ⟨hle', hfound', _⟩ := Top.places_nd_place_spec hpl'
      have hidxlt : idx.val < 8 := by have : idx.val ≠ 8 := fun h8 => hidx8 (UScalar.eq_of_val_eq h8); omega
      obtain ⟨ha0, hmap'⟩ := hfound' hidxlt
      obtain ⟨en', hen', hentFinal⟩ := Library.bind_ok_inv hent'
      obtain ⟨_, hget'⟩ := places_slice_get_eq s'.nd.cache hen'
      rw [hget'] at hmap'; obtain rfl := Option.some.inj hmap'
      cases hf' : en'.failed with
      | true => rw [hf', ite_eq_left rfl] at hentFinal; cases Library.ok_inj hentFinal
      | false =>
        rw [hf', ite_eq_right Bool.false_ne_true] at hentFinal
        obtain rfl := Option.some.inj (Library.ok_inj hentFinal)
        obtain ⟨n0, hn0, hn0a, hn0f, hn0r, hn0l⟩ : ∃ n0, s.nd.cache.val[idx.val]? = some n0 ∧
            n0.address = en'.address ∧ n0.failed = false ∧ n0.entry.reach ≠ .Incomplete ∧ n0.entry.link = mac := by
          rw [hupd] at hget'
          by_cases hia : idx.val = at_.val
          · rw [hia, List.getElem?_set_self (by rw [s.nd.cache.property]; exact hat)] at hget'
            obtain rfl := Option.some.inj hget'
            rcases hcase with hno | ⟨haddr, hlk, hnf, hnr⟩
            · rw [hno, LinkEffect.no_neighbour6_eq] at ha0; exact absurd rfl ha0
            · rw [hia]; exact ⟨row, hget, haddr.symm, hnf, hnr, hlk.symm.trans hen_ne.2⟩
          · rw [List.getElem?_set_ne (Ne.symm hia)] at hget'
            exact ⟨en', hget', rfl, hf', hen_ne.1, hen_ne.2⟩
        obtain ⟨pl, hpl, _⟩ := Top.places_nd_place_ok s.nd en'.address
        have hpleq : pl = idx := Top.places_nd_place_eq_of_nodup hextra hidxlt hn0 (hn0a.symm ▸ ha0) (hn0a ▸ hpl)
        subst hpleq
        obtain ⟨en0, hen0, hen0v⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; exact hidxlt))
        have heq0 : en0 = n0 := by
          have hg : s.nd.cache.val[pl.val]? = some en0 := by
            rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; exact hidxlt)]
            simpa [Array.val_to_slice] using congrArg some hen0v.symm
          rw [hn0] at hg; exact (Option.some.inj hg).symm
        subst heq0
        have hent0 : nd.Nd.entry Effect.Places.placesMem s.nd en'.address = ok (some en0.entry) := by
          unfold nd.Nd.entry; rw [hpl, Std.bind_ok]
          change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache) _ = _
          rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
          dsimp only
          rw [show Slice.len s.nd.cache.to_slice = 8#usize from
            UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property]),
            ite_eq_right hidx8, hen0, Std.bind_ok, hn0f, ite_eq_right Bool.false_ne_true]
        rw [hent0, Std.bind_ok]
        dsimp only
        cases hrc0 : en0.entry.reach with
        | Incomplete => exact absurd hrc0 hn0r
        | Reachable | Stale | Delay | Probe => rw [Std.bind_ok, ite_eq_right Bool.false_ne_true, hn0l]

private theorem places_apply6_no_actions_update_preserves {s s' : PLink} {now : U64}
    {at_ : Usize} {row : nd.Neighbour6} (target : U128) (en' : nd.Entry)
    (hinv : Effect.Interface.PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hat : at_.val < 8)
    (hget : s.nd.cache.val[at_.val]? = some row) (hne0 : row.address ≠ 0#u128)
    (hnf : row.failed = false) (hnr : row.entry.reach ≠ .Incomplete) (hdiff : en'.reach ≠ row.entry.reach)
    (hlink : en'.link = row.entry.link)
    (hreach' : en'.reach = .Stale ∨ (en'.reach = .Delay ∧ row.address = target))
    (h : discovery.Link.apply6 Effect.Places.placesMem s now row.address (some en') nd.NO_ACTIONS .No = ok s') :
    PlacesSending6Keeps now target s s' ∧ ∃ enx, s'.nd.cache.val[at_.val]? = some enx ∧ enx.address = row.address := by
  have hact := LinkEffect.no_actions_eq
  cases (LinkEffect.apply6_effect Effect.Places.placesMem s now row.address (some en') nd.NO_ACTIONS .No s').mp h with
  | unreachable _ hunr _ => rw [hact] at hunr; cases hunr
  | @kept s1 pl len hsettle hrest =>
    have hs1eq : s1 = s := by cases hsettle.routers with | keep _ => rfl | remove hrem _ => rw [hact] at hrem; cases hrem
    rw [hs1eq] at hsettle hrest
    have hlen8 : len = 8#usize := by have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs; exact (Library.ok_inj hs).symm
    have hpleq : pl = at_ := Top.places_nd_place_eq_of_nodup hextra hat hget hne0 hsettle.place
    rw [hlen8, hpleq] at hrest
    have hne8 : at_ ≠ 8#usize := fun h8 => by have := congrArg UScalar.val h8; change at_.val = 8 at this; omega
    cases hrest with
    | full hmiss _ _ | evictRefused hmiss _ _ _ _ _ _ _ _ | fresh hmiss _ _ _ _ => exact absurd hmiss hne8
    | update _ hplace =>
      have hfromFin : ∀ {r' : nd.Neighbour6},
          discovery.Link.finish_apply6 Effect.Places.placesMem s now at_ r' = ok s' →
          r'.address = row.address → r'.entry = en' → r'.failed = false →
          r'.want_ns = .Nothing → r'.ns_spaced_from = row.ns_spaced_from →
          (en'.reach = .Delay →
            discovery.active_at (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS) = ok r'.deadline) →
          PlacesSending6Keeps now target s s' ∧ ∃ enx, s'.nd.cache.val[at_.val]? = some enx ∧ enx.address = row.address := by
        intro r' hfin hr'a hr'e hr'f hr'w hr'sp hr'dl
        obtain ⟨rows, back, written, hmut, hupd, hkeeps, _⟩ :=
          LinkEffect.finish_apply6_writes Effect.Places.placesMem hfin
        obtain ⟨mid, hmidK, hresOwed⟩ := LinkEffect.finish_apply6_settles Effect.Places.placesMem hfin
        change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.cache = ok (rows, back) at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        obtain ⟨w1, hw1, hw1v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.nd.cache.to_slice at_ r' (by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; exact hat))
        obtain rfl := Library.ok_inj (hupd.symm.trans hw1)
        have hcacheEq : s'.nd.cache.val = s.nd.cache.val.set at_.val r' := by
          rw [hkeeps.nd_cache]
          have hlenw : written.val.length = 8 := by rw [hw1v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice, s.nd.cache.property]
          rw [LinkLayerState.arrayMutBack_val _ _ hlenw, hw1v]
          simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
        have hns' : (∀ n ∈ s.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale) →
            (∀ n ∈ s'.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale) := by
          intro hns n hn hf
          rw [hcacheEq] at hn
          rcases List.mem_or_eq_of_mem_set hn with hmem | rfl
          · exact hns n hmem hf
          · rw [hr'f] at hf; cases hf
        have hcs' : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 →
            n ∈ s.nd.cache.val ∨ ((∃ old ∈ s.nd.cache.val, old.address = n.address ∧ old.failed = false) ∧
              n.failed = false ∧ n.want_ns = .Nothing ∧
              (n.entry.reach = .Stale ∨ (n.entry.reach = .Delay ∧ n.address = target))) := by
          intro n hn _
          rw [hcacheEq] at hn
          rcases List.mem_or_eq_of_mem_set hn with hmem | rfl
          · exact Or.inl hmem
          · exact Or.inr ⟨⟨row, List.mem_of_getElem? hget, hr'a.symm, hnf⟩, hr'f, hr'w, hr'e ▸ hr'a ▸ hreach'⟩
        have hdl' : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 → n.entry.reach = .Delay →
            n ∈ s.nd.cache.val ∨
              discovery.active_at (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS) = ok n.deadline := by
          intro n hn _ hd
          rw [hcacheEq] at hn
          rcases List.mem_or_eq_of_mem_set hn with hmem | rfl
          · exact Or.inl hmem
          · exact Or.inr (hr'dl (hr'e ▸ hd))
        have hlive' : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach ≠ .Incomplete →
            ∃ n' ∈ s'.nd.cache.val, n'.address = n.address ∧ n'.failed = false ∧ n'.entry.reach ≠ .Incomplete := by
          intro n hn _ hfn hnrn
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          by_cases hja : j = at_.val
          · subst hja
            have hreq : (s.nd.cache.val[at_.val]'hj) = row := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hget)
            refine ⟨r', by rw [hcacheEq]; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s.nd.cache.property]; exact hat)),
              hr'a.trans (by rw [hreq]), hr'f, ?_⟩
            rw [hr'e]; rcases hreach' with hs | ⟨hd, _⟩
            · simp [hs]
            · simp [hd]
          · exact ⟨s.nd.cache.val[j]'hj, by rw [hcacheEq]; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hja), List.getElem?_eq_getElem hj]),
              rfl, hfn, hnrn⟩
        have hask' : ∀ (addr : U128) (t : Nat), addr ≠ 0#u128 →
            ((∃ n ∈ s.nd.cache.val, n.address = addr ∧ n.address ≠ 0#u128 ∧ ∃ ta, n.ns_spaced_from = .At ta ∧ t ≤ ta.val) ∨
              ((∀ n ∈ s.nd.cache.val, n.address ≠ addr) ∧ ∃ ta, LinkLayerState.lastAsked s.nd.ns_unheld (LinkLayerState.ip6Of addr) = .At ta ∧ t ≤ ta.val)) →
            ((∃ n ∈ s'.nd.cache.val, n.address = addr ∧ n.address ≠ 0#u128 ∧ ∃ ta, n.ns_spaced_from = .At ta ∧ t ≤ ta.val) ∨
              ((∀ n ∈ s'.nd.cache.val, n.address ≠ addr) ∧ ∃ ta, LinkLayerState.lastAsked s'.nd.ns_unheld (LinkLayerState.ip6Of addr) = .At ta ∧ t ≤ ta.val)) := by
          intro addr t _ h0
          rcases h0 with ⟨n, hn, hna, hnz, ta, hsp, htle⟩ | ⟨hnone, ta, hla, htle⟩
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            have hjlt : j < 8 := by rw [s.nd.cache.property] at hj; exact hj
            by_cases hja : j = at_.val
            · subst hja
              have hreq : (s.nd.cache.val[at_.val]'hj) = row := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hget)
              left; refine ⟨r', by rw [hcacheEq]; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s.nd.cache.property]; exact hat)),
                hr'a.trans (hreq ▸ hna), hr'a ▸ hne0, ta, hr'sp.trans (hreq ▸ hsp), htle⟩
            · left; refine ⟨s.nd.cache.val[j]'hj, ?_, hna, hnz, ta, hsp, htle⟩
              rw [hcacheEq]; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hja), List.getElem?_eq_getElem hj])
          · right; refine ⟨fun n hn => ?_, ta, by rw [hkeeps.nd_ns_unheld]; exact hla, htle⟩
            rw [hcacheEq] at hn
            rcases List.mem_or_eq_of_mem_set hn with hm | rfl
            · exact hnone n hm
            · rw [hr'a]; exact hnone row (List.mem_of_getElem? hget)
        have howed' : ∀ {R : Type} {p : Nat} {v : View R},
            (∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
              nd.Nd.resolved Effect.Places.placesMem s.nd (core.num.U128.from_be_bytes a) = ok (some mac) →
              BroadcastFreeReaches p v a.val mac.val) →
            PlacesOwedInv p v s → PlacesOwedInv p v s' := by
          intro R p v hres ho
          have hmidOwed : PlacesOwedInv p v mid := by
            unfold PlacesOwedInv owedList at ho ⊢; rw [hmidK.owed, hmidK.owed_start, hmidK.owed_len]; exact ho
          have hresRow : nd.Nd.resolved Effect.Places.placesMem s.nd row.address = ok (some row.entry.link) := by
            unfold nd.Nd.resolved nd.Nd.entry
            rw [hsettle.place, Std.bind_ok]
            change Std.bind (Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache) _) _ = _
            rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
            have hlen8c : Slice.len s.nd.cache.to_slice = 8#usize :=
              UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property])
            rw [hlen8c, hpleq, ite_eq_right hne8]
            obtain ⟨n0, hn0, hn0v⟩ := LinkStationSend.ok_of_spec
              (Slice.index_usize_spec s.nd.cache.to_slice at_ (by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; exact hat))
            have hn0_eq : n0 = row := by
              have hg := (places_slice_get_eq s.nd.cache hn0).2; rw [hget] at hg; exact Option.some.inj hg.symm
            rw [hn0, Std.bind_ok, hn0_eq, hnf, ite_eq_right Bool.false_ne_true, Std.bind_ok]
            cases hrc : row.entry.reach with
            | Incomplete => exact absurd hrc hnr
            | Reachable | Stale | Delay | Probe => dsimp only; rw [hrc]; simp
          have hbr : BroadcastFreeReaches p v (core.num.U128.to_be_bytes r'.address).val r'.entry.link.val := by
            rw [hr'a, hr'e, hlink]
            exact hres (core.num.U128.to_be_bytes row.address) row.entry.link (by rw [AddressOctets.u128_from_to]; exact hresRow)
          exact places_resolve_owed_na_preserves (by rw [hmidK.owed_start]; exact hinv.owed_start_lt)
            (by rw [hmidK.owed_len]; exact hinv.owed_len_le) (fun _ => hbr) hmidOwed hresOwed
        exact ⟨⟨⟨hkeeps.medium, hkeeps.address, hkeeps.device_mtu, hkeeps.nd_link_mtu, hkeeps.nd_own, hkeeps.nd_own_len⟩,
          ⟨hkeeps.addresses, hkeeps.addresses_len, hkeeps.unreachable_ms, hkeeps.nd_retrans_ms, hkeeps.receive_limit⟩,
          howed',
          ⟨hkeeps.neighbours, hkeeps.neighbours_used, hkeeps.neighbour_hint, hkeeps.ipv4_broadcasts, hkeeps.broadcasts_len, hkeeps.now⟩,
          ⟨hkeeps.owed_up, hkeeps.owed_up_start, hkeeps.owed_up_len⟩,
          hns', fun a mac hr => places_nd_resolved_of_single_update hextra hat hget hcacheEq
            (Or.inr ⟨hr'a, hr'e ▸ hlink, hnf, hnr⟩) a mac hr, hcs', hlive', hdl', hask',
          fun ⟨hleC, hleU⟩ => ⟨fun n hn t ht => by
            rw [hcacheEq] at hn; rw [hkeeps.now]
            rcases List.mem_or_eq_of_mem_set hn with hm | rfl
            · exact hleC n hm t ht
            · exact hleC row (List.mem_of_getElem? hget) t (hr'sp.symm.trans ht),
            by rw [hkeeps.now, hkeeps.nd_ns_unheld]; exact hleU⟩⟩,
          r', by rw [hcacheEq, List.getElem?_set_self (by rw [s.nd.cache.property]; exact hat)], hr'a⟩
      have hfin := hplace.finish
      have hsl_eq := hplace.slice
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok _ at hsl_eq
      rw [LinkLayerState.array_as_ref_eq] at hsl_eq; obtain rfl := Library.ok_inj hsl_eq
      have hread_eq := Option.some.inj ((places_slice_get_eq s.nd.cache hplace.row).2.symm.trans hget)
      cases hplace.evict with
      | note hf _ _ _ => cases hf
      | keep _ =>
        have hsp_eq := by
          have hs := hplace.spacing; simp only [Bool.false_eq_true, ↓reduceIte] at hs
          rw [hread_eq] at hs; exact (Library.ok_inj hs).symm
        have hsame_false := by
          have hsr := hplace.sameReach; rw [hread_eq] at hsr
          unfold discovery.same_reach at hsr
          cases h1 : row.entry.reach <;> cases h2 : en'.reach <;> rw [h1, h2] at hsr hdiff <;>
            first | exact absurd rfl hdiff | exact (Library.ok_inj hsr).symm
        exact hfromFin hfin rfl rfl rfl
          (by simp [LinkEffect.no_actions_eq, LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, LinkEffect.apply6Moved, hsame_false])
          hsp_eq (fun hd => by
            have hst := hplace.stamp
            rw [show LinkEffect.apply6Moved false _ _ = true by simp [LinkEffect.apply6Moved, hsame_false],
              show LinkEffect.apply6Restamp true .No en'.reach nd.NO_ACTIONS.solicit = true by simp [LinkEffect.apply6Restamp]] at hst
            cases hst with
            | keep h => cases h
            | stamp _ htim =>
              cases htim with
              | delay _ hact => exact hact
              | incomplete h | reachable h _ | stale h | probe h => rw [hd] at h; cases h)

private theorem places_set_dest_inv_aux {s : PLink} {n' : Effect.Places.PNd} {dst hop : U128}
    (hinv : Effect.Interface.PlacesLinkInv s) (h : nd.Nd.set_dest Effect.Places.placesMem s.nd dst hop = ok n') :
    Effect.Interface.PlacesLinkInv { s with nd := n' } := by
  unfold nd.Nd.set_dest at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.dests = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  split at h
  · obtain rfl := Library.ok_inj h; exact Top.placesLinkInv_copy hinv
  · dsimp only at h
    split at h
    · obtain rfl := Library.ok_inj h; exact Top.placesLinkInv_copy hinv
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨i, _⟩, hi, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj h
      have hlt : i.val < 8 := by
        split at hi
        · obtain ⟨i1, _, hi⟩ := Library.bind_ok_inv hi; obtain ⟨i2, hrem, hi⟩ := Library.bind_ok_inv hi
          obtain ⟨rfl, _⟩ := Library.ok_pair_inj hi
          have hlen8 : Slice.len s.nd.dests.to_slice = 8#usize :=
            UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.dests.property])
          rw [hlen8] at hrem
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.rem_spec (x := i1) (y := 8#usize) (by decide))
          obtain rfl := Library.ok_inj (hrem.symm.trans hr)
          have h8 : (8#usize).val = 8 := rfl; rw [hrv, h8]; exact Nat.mod_lt _ (by decide)
        · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hi; exact hinv.dest_next_lt
      exact { hinv with dest_next_lt := hlt }

/-- `discovery::Link::sending6` preserves static/IPv4 fields, `nd.own`,
`nd_failed_not_stale`, `nd.Nd.resolved` containment, NUD probe/delay invariants,
and `PlacesAskedInv` spacing on Ethernet links. -/
theorem places_sending6_preserves {s s' : PLink} {now : U64} {address dst : U128}
    (hinv : Effect.Interface.PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hns : ∀ n ∈ s.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale)
    (h : discovery.Link.sending6 Effect.Places.placesMem s now address dst = ok s') :
    PlacesSending6Keeps now address s s' := by
  unfold discovery.Link.sending6 at h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact PlacesSending6Keeps.refl now address s
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    obtain ⟨hk1, hi1, hx1⟩ : PlacesSending6Keeps now address s s1 ∧ Effect.Interface.PlacesLinkInv s1 ∧ Top.ExtraSettleInv s1 := by
      split at hs1
      · obtain ⟨n1, hsd, hs1⟩ := Library.bind_ok_inv hs1; obtain rfl := Library.ok_inj hs1
        have hfr1 := LinkEffect.set_dest_frame Effect.Places.placesMem hsd
        have hi1 := places_set_dest_inv_aux hinv hsd
        rw [hfr1] at hi1 ⊢
        exact ⟨PlacesSending6Keeps.of_nd_only rfl id
            (fun _ _ hr => hr) (fun _ hn _ => Or.inl hn) (fun x hx _ hfx hnrx => ⟨x, hx, rfl, hfx, hnrx⟩)
            (fun _ hn _ _ => Or.inl hn) (fun _ _ _ h0 => h0) id,
          hi1, Top.extraSettleInv_copy hextra (h14 := hextra.now_lt_max)⟩
      · obtain rfl := Library.ok_inj hs1; exact ⟨PlacesSending6Keeps.refl now address s, hinv, hextra⟩
    obtain ⟨at_, hplace, h⟩ := Library.bind_ok_inv h; obtain ⟨clen, hclen, h⟩ := Library.bind_ok_inv h
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    by_cases hat8 : at_ = 8#usize
    · rw [ite_eq_left hat8] at h; obtain rfl := Library.ok_inj h; exact hk1
    · rw [ite_eq_right hat8] at h
      obtain ⟨hle, hfound, _⟩ := Top.places_nd_place_spec hplace
      have hatlt : at_.val < 8 := by have : at_.val ≠ 8 := fun h8 => hat8 (UScalar.eq_of_val_eq h8); omega
      obtain ⟨haddr0, hmap1⟩ := hfound hatlt
      obtain ⟨sl1, hsl1, h⟩ := Library.bind_ok_inv h
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl1 at hsl1
      rw [LinkLayerState.array_as_ref_eq] at hsl1; obtain rfl := Library.ok_inj hsl1
      obtain ⟨n, hn, h⟩ := Library.bind_ok_inv h; obtain ⟨_, hget1⟩ := places_slice_get_eq s1.nd.cache hn
      rw [hget1] at hmap1
      have hna_eq : n.address = address := Option.some.inj hmap1
      obtain ⟨⟨r, b3⟩, hrb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨sw, b4⟩, hsb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
      obtain ⟨hk2, hi2, hx2, hslot2⟩ : PlacesSending6Keeps now address s1 s2 ∧ Effect.Interface.PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧
          ((∃ enx, s2.nd.cache.val[at_.val]? = some enx ∧ enx.address = n.address) ∨
            s2.nd.cache.val[at_.val]? = some nd.NO_NEIGHBOUR6) := by
        by_cases hcond : (b3 && b4) = true
        · rw [ite_eq_left hcond] at hs2
          have hbt3 : b3 = true := (Bool.and_eq_true _ _ |>.mp hcond).1
          have hbt4 : b4 = true := (Bool.and_eq_true _ _ |>.mp hcond).2
          have hreq : r = .Reachable ∧ n.entry.reach = .Reachable := by
            cases hr : n.entry.reach <;> rw [hr] at hrb <;>
              (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrb; first | exact ⟨rfl, rfl⟩ | cases hbt3)
          have hweq : sw = .Nothing ∧ n.want_ns = .Nothing := by
            cases hw : n.want_ns <;> rw [hw] at hsb <;>
              (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb; first | exact ⟨rfl, rfl⟩ | cases hbt4)
          rw [show { n with entry := { n.entry with reach := r }, want_ns := sw } = n by
            rw [hreq.1.trans hreq.2.symm, hweq.1.trans hweq.2.symm]] at hs2
          unfold discovery.Link.neighbour_timer at hs2
          cases hnf : n.failed with
          | true => exact absurd hreq.2 ((hx1.cache_deadline_inv at_.val hatlt n hget1 (hna_eq ▸ haddr0)).1 hnf).2
          | false =>
            rw [hnf, ite_eq_right Bool.false_ne_true, hreq.2] at hs2; dsimp only at hs2
            rw [LinkLayerState.elapsed_spec, Std.bind_ok] at hs2
            by_cases hel : decide (n.since.val + s1.nd.reachable_ms.val ≤ now.val) = true
            · rw [ite_eq_left hel, LinkEffect.nud_step_reachable_timeout hreq.2] at hs2
              simp only [Std.bind_ok, Std.uncurry_apply_pair] at hs2
              have hi2 := (Top.places_apply6_inv hi1 hs2).1
              have hx2 := (Top.places_apply6_extra_inv hx1 (hk1.cfg.1 ▸ hmed)
                (fun h => by rw [LinkEffect.no_actions_eq] at h; cases h)
                (fun h => absurd (by rw [LinkEffect.no_actions_eq]) h) hs2).1
              obtain ⟨hk2, hslot2⟩ := places_apply6_no_actions_update_preserves address
                { n.entry with reach := .Stale } hi1 hx1 hatlt hget1 (hna_eq ▸ haddr0)
                hnf (by rw [hreq.2]; simp) (by rw [hreq.2]; intro hc; cases hc) rfl (Or.inl rfl) hs2
              exact ⟨hk2, hi2, hx2, Or.inl hslot2⟩
            · rw [ite_eq_right hel] at hs2; obtain rfl := Library.ok_inj hs2
              exact ⟨PlacesSending6Keeps.refl now address s1, hi1, hx1, Or.inl ⟨n, hget1, rfl⟩⟩
        · rw [ite_eq_right hcond] at hs2; obtain rfl := Library.ok_inj hs2
          exact ⟨PlacesSending6Keeps.refl now address s1, hi1, hx1, Or.inl ⟨n, hget1, rfl⟩⟩
      obtain ⟨sl2, hsl2, h⟩ := Library.bind_ok_inv h
      change Array.Insts.CoreConvertAsRefSlice.as_ref s2.nd.cache = ok sl2 at hsl2
      rw [LinkLayerState.array_as_ref_eq] at hsl2; obtain rfl := Library.ok_inj hsl2
      obtain ⟨n1, hn1, h⟩ := Library.bind_ok_inv h; obtain ⟨_, hget2⟩ := places_slice_get_eq s2.nd.cache hn1
      obtain ⟨⟨r1, b5⟩, hrb5, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      cases hb5 : b5 with
      | false => rw [hb5, ite_eq_right Bool.false_ne_true] at h; obtain rfl := Library.ok_inj h; exact hk1.trans hk2
      | true =>
        rw [hb5, ite_eq_left rfl] at h
        have hr1eq : r1 = .Stale ∧ n1.entry.reach = .Stale := by
          cases hr : n1.entry.reach <;> rw [hr] at hrb5 <;>
            (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrb5; first | exact ⟨rfl, rfl⟩ | cases hb5)
        have hn1f : n1.failed = false := by
          cases hnf1 : n1.failed with
          | false => rfl
          | true => exact absurd hr1eq.2 ((hk1.trans hk2).nd_failed_not_stale hns n1 (List.mem_of_getElem? hget2) hnf1)
        rw [show { n1.entry with reach := r1 } = n1.entry by rw [hr1eq.1.trans hr1eq.2.symm],
          LinkEffect.nud_step_send_stale n1.entry.router hr1eq.2] at h
        simp only [Std.bind_ok, Std.uncurry_apply_pair] at h
        have hn1a : n1.address = address := by
          rcases hslot2 with ⟨enx, hg, hae⟩ | hg
          · rw [hget2] at hg; obtain rfl := Option.some.inj hg; exact hae.trans hna_eq
          · rw [hget2] at hg; obtain rfl := Option.some.inj hg
            rw [LinkEffect.no_neighbour6_eq] at hr1eq; cases hr1eq.2
        rw [← hn1a] at h
        obtain ⟨hk3, _⟩ := places_apply6_no_actions_update_preserves address
          { n1.entry with reach := .Delay } hi2 hx2 hatlt hget2 (hn1a ▸ haddr0)
          hn1f (by rw [hr1eq.2]; simp) (by rw [hr1eq.2]; intro hc; cases hc) rfl (Or.inr ⟨rfl, hn1a⟩) h
        exact (hk1.trans hk2).trans hk3

/-- Generic preservation across `Link::wrap`: decomposes through `destination_for_send`,
`advance`, `set_dest`, and at most two `NO_ACTIONS` NUD updates (`Reachable -> Stale`
and `Stale -> Delay`). -/
theorem places_wrap_pres {P : PLink → Prop} {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hinv : Effect.Interface.PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hP : P s)
    (hdest : ∀ {a b : PLink} {o}, Effect.Interface.PlacesLinkInv a → Top.ExtraSettleInv a → P a →
      Link.destination_for_send Effect.Places.placesMem a req.next_hop = ok (o, b) → P b)
    (hadv : ∀ {a b : PLink}, Effect.Interface.PlacesLinkInv a → Top.ExtraSettleInv a → a.medium = .Ethernet → P a →
      Link.advance Effect.Places.placesMem a (Machines.callNow now) = ok b → P b)
    (hset : ∀ {a : PLink} {d dn}, Effect.Interface.PlacesLinkInv a → Top.ExtraSettleInv a → a.medium = .Ethernet →
      a.now = LinkEffect.advancedNow s.now (Machines.callNow now) → P a →
      P { a with nd := { a.nd with dests := d, dest_next := dn } })
    (happly : ∀ {a b : PLink} {pl : Usize} {row : nd.Neighbour6} {en : nd.Entry},
      Effect.Interface.PlacesLinkInv a → Top.ExtraSettleInv a → a.medium = .Ethernet →
      a.now = LinkEffect.advancedNow s.now (Machines.callNow now) → P a →
      pl.val < 8 → a.nd.cache.val[pl.val]? = some row → row.address ≠ 0#u128 →
      ((row.failed = false ∧ row.entry.reach = .Reachable ∧ row.want_ns = .Nothing ∧
          en = { row.entry with reach := .Stale }) ∨
        (row.entry.reach = .Stale ∧ en = { row.entry with reach := .Delay })) →
      discovery.Link.apply6 Effect.Places.placesMem a a.now row.address (some en) nd.NO_ACTIONS .No = ok b →
      P b)
    (hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Effect.Places.placesMem s now req out = ok (s', out')) :
    P s' := by
  cases LinkEffect.wrap_to_run Effect.Places.placesMem hwrap with
  | bare _ => exact hP
  | unknown _ hasked => exact hdest hinv hextra hP hasked
  | @resolved _ sd _ _ _ hasked hwrote =>
    have hfr := LinkEffect.destination_for_send_frame hasked
    have hi_sd : Effect.Interface.PlacesLinkInv sd := Top.placesLinkInv_copy (s' := sd) hinv
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    have hx_sd : Top.ExtraSettleInv sd := by
      cases LinkEffect.destination_for_send_to_run Effect.Places.placesMem hasked with
      | kept _ _ => exact hextra
      | remembered _ _ hrem => exact Top.places_remember_neighbour_extra_inv hextra hrem
    have hP_sd : P sd := hdest hinv hextra hP hasked
    cases LinkEffect.wrap_resolved_to_run Effect.Places.placesMem hwrote with
    | bare _ | v4 _ _ _ _ => exact hP_sd
    | @v6 a _ _ _ hmed _ hw6 _ _ =>
      unfold Link.wrapping6 at hw6
      obtain ⟨sA, hadv0, hw6⟩ := Library.bind_ok_inv hw6
      have hiA := Effect.Interface.places_advance_inv hi_sd hadv0
      have hxA := Top.places_advance_extra_inv hx_sd hadv0
      have hPA := hadv hi_sd hx_sd hmed hP_sd hadv0
      have hA_eq : sA = LinkEffect.advancedLink sd (Machines.callNow now) :=
        Library.ok_inj (hadv0.symm.trans (LinkEffect.advance_eq Effect.Places.placesMem sd (Machines.callNow now)))
      have hmedA : sA.medium = .Ethernet := by rw [hA_eq]; exact hmed
      have hnowA : sA.now = LinkEffect.advancedNow s.now (Machines.callNow now) := by
        rw [hA_eq]; show LinkEffect.advancedNow sd.now _ = _; rw [show sd.now = s.now by rw [hfr]]
      obtain ⟨_, _, hw6⟩ := Library.bind_ok_inv hw6
      unfold discovery.Link.sending6 at hw6
      obtain ⟨bdis, _, hw6⟩ := Library.bind_ok_inv hw6
      cases bdis with
      | true => simp only [↓reduceIte] at hw6; obtain rfl := Library.ok_inj hw6; exact hPA
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hw6
        obtain ⟨_, _, hw6⟩ := Library.bind_ok_inv hw6; obtain ⟨_, _, hw6⟩ := Library.bind_ok_inv hw6
        obtain ⟨sB, hsB, hw6⟩ := Library.bind_ok_inv hw6
        have hB : Effect.Interface.PlacesLinkInv sB ∧ Top.ExtraSettleInv sB ∧ sB.medium = .Ethernet ∧
            sB.now = sA.now ∧ P sB := by
          split at hsB
          · obtain ⟨n1, hsd1, hsB⟩ := Library.bind_ok_inv hsB; obtain rfl := Library.ok_inj hsB
            have hfr1 := LinkEffect.set_dest_frame Effect.Places.placesMem hsd1
            have hiB := places_set_dest_inv_aux hiA hsd1
            rw [hfr1] at hiB ⊢
            exact ⟨hiB, Top.extraSettleInv_copy hxA (h14 := hxA.now_lt_max), hmedA, rfl,
              hset hiA hxA hmedA hnowA hPA⟩
          · obtain rfl := Library.ok_inj hsB; exact ⟨hiA, hxA, hmedA, rfl, hPA⟩
        obtain ⟨pl, hpl, hw6⟩ := Library.bind_ok_inv hw6
        rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hw6
        by_cases hpl8 : pl = 8#usize
        · rw [ite_eq_left hpl8] at hw6; obtain rfl := Library.ok_inj hw6; exact hB.2.2.2.2
        · rw [ite_eq_right hpl8] at hw6
          obtain ⟨hle, hfound, _⟩ := Top.places_nd_place_spec hpl
          have hplt8 : pl.val < 8 := by have : pl.val ≠ 8 := fun h8 => hpl8 (UScalar.eq_of_val_eq h8); omega
          obtain ⟨haddr0, hmapB⟩ := hfound hplt8
          obtain ⟨sl, hsl, hw6⟩ := Library.bind_ok_inv hw6
          change Array.Insts.CoreConvertAsRefSlice.as_ref sB.nd.cache = ok sl at hsl
          rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
          obtain ⟨n, hn, hw6⟩ := Library.bind_ok_inv hw6
          obtain ⟨_, hgetn⟩ := places_slice_get_eq sB.nd.cache hn
          rw [hgetn] at hmapB
          have hna : n.address = core.num.U128.from_be_bytes a := Option.some.inj hmapB
          obtain ⟨⟨r0, b2⟩, hr0, hw6⟩ := Library.bind_ok_inv hw6; simp only [Std.uncurry_apply_pair] at hw6
          obtain ⟨⟨s0, b3⟩, hs0, hw6⟩ := Library.bind_ok_inv hw6; simp only [Std.uncurry_apply_pair] at hw6
          obtain ⟨sC, hsC, hw6⟩ := Library.bind_ok_inv hw6
          have hC : Effect.Interface.PlacesLinkInv sC ∧ Top.ExtraSettleInv sC ∧ sC.medium = .Ethernet ∧
              sC.now = sA.now ∧ P sC ∧
              ∃ enx, sC.nd.cache.val[pl.val]? = some enx ∧ enx.address = core.num.U128.from_be_bytes a := by
            by_cases hbt : (b2 && b3) = true
            · rw [ite_eq_left hbt] at hsC
              have hrc_eq : r0 = .Reachable ∧ n.entry.reach = .Reachable := by
                have hb2 := (Bool.and_eq_true _ _ |>.mp hbt).1
                cases hrc : n.entry.reach <;> rw [hrc] at hr0 <;>
                  (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hr0; first | exact ⟨rfl, rfl⟩ | cases hb2)
              have hs0_eq : s0 = .Nothing ∧ n.want_ns = .Nothing := by
                have hb3 := (Bool.and_eq_true _ _ |>.mp hbt).2
                cases hwn : n.want_ns <;> rw [hwn] at hs0 <;>
                  (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hs0; first | exact ⟨rfl, rfl⟩ | cases hb3)
              rw [show ({ n with entry := { n.entry with reach := r0 }, want_ns := s0 } : nd.Neighbour6) = n by
                rw [hrc_eq.1.trans hrc_eq.2.symm, hs0_eq.1.trans hs0_eq.2.symm]] at hsC
              unfold discovery.Link.neighbour_timer at hsC
              cases hnf : n.failed with
              | true => exact absurd hrc_eq.2 ((hB.2.1.cache_deadline_inv pl.val hplt8 n hgetn (hna ▸ haddr0)).1 hnf).2
              | false =>
                rw [hnf, ite_eq_right Bool.false_ne_true, hrc_eq.2] at hsC; dsimp only at hsC
                obtain ⟨bel, _, hsC⟩ := Library.bind_ok_inv hsC
                cases bel with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hsC; obtain rfl := Library.ok_inj hsC
                  exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2, n, hgetn, hna⟩
                | true =>
                  simp only [↓reduceIte] at hsC
                  rw [LinkEffect.nud_step_reachable_timeout hrc_eq.2] at hsC
                  simp only [Std.bind_ok, Std.uncurry_apply_pair] at hsC
                  have hiC := (Top.places_apply6_inv hB.1 hsC).1
                  have hxC := (Top.places_apply6_extra_inv hB.2.1 (by rw [hB.2.2.1]; simp)
                    (fun hc => by rw [LinkEffect.no_actions_eq] at hc; cases hc)
                    (fun hc => absurd (by rw [LinkEffect.no_actions_eq]) hc) hsC).1
                  obtain ⟨hkC, enx, hgenx, haenx⟩ := places_apply6_no_actions_update_preserves
                    (core.num.U128.from_be_bytes a) { n.entry with reach := .Stale } hB.1 hB.2.1 hplt8 hgetn
                    (hna ▸ haddr0) hnf (by rw [hrc_eq.2]; simp) (by rw [hrc_eq.2]; intro hc; cases hc) rfl (Or.inl rfl) hsC
                  exact ⟨hiC, hxC, hkC.cfg.1.trans hB.2.2.1, hkC.v4.2.2.2.2.2.trans hB.2.2.2.1,
                    happly hB.1 hB.2.1 hB.2.2.1 (hB.2.2.2.1.trans hnowA) hB.2.2.2.2 hplt8 hgetn (hna ▸ haddr0)
                      (Or.inl ⟨hnf, hrc_eq.2, hs0_eq.2, rfl⟩) (hB.2.2.2.1.symm ▸ hsC),
                    enx, hgenx, haenx.trans hna⟩
            · rw [ite_eq_right hbt] at hsC; obtain rfl := Library.ok_inj hsC
              exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2, n, hgetn, hna⟩
          obtain ⟨sl2, hsl2, hw6⟩ := Library.bind_ok_inv hw6
          change Array.Insts.CoreConvertAsRefSlice.as_ref sC.nd.cache = ok sl2 at hsl2
          rw [LinkLayerState.array_as_ref_eq] at hsl2; obtain rfl := Library.ok_inj hsl2
          obtain ⟨n1, hn1, hw6⟩ := Library.bind_ok_inv hw6
          obtain ⟨_, hgetn1⟩ := places_slice_get_eq sC.nd.cache hn1
          obtain ⟨⟨r1, b4⟩, hr1, hw6⟩ := Library.bind_ok_inv hw6; simp only [Std.uncurry_apply_pair] at hw6
          cases b4 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hw6; obtain rfl := Library.ok_inj hw6; exact hC.2.2.2.2.1
          | true =>
            simp only [↓reduceIte] at hw6
            have hr1_st : r1 = .Stale ∧ n1.entry.reach = .Stale := by
              cases hrc : n1.entry.reach <;> rw [hrc] at hr1 <;>
                (obtain ⟨rfl, hb4⟩ := Library.ok_pair_inj hr1; first | exact ⟨rfl, rfl⟩ | cases hb4)
            rw [show { n1.entry with reach := r1 } = n1.entry by rw [hr1_st.1.trans hr1_st.2.symm],
              LinkEffect.nud_step_send_stale n1.entry.router hr1_st.2] at hw6
            simp only [Std.bind_ok, Std.uncurry_apply_pair] at hw6
            obtain ⟨enx, hgenx, haenx⟩ := hC.2.2.2.2.2
            rw [hgetn1] at hgenx; obtain rfl := Option.some.inj hgenx
            rw [← haenx] at hw6
            exact happly hC.1 hC.2.1 hC.2.2.1 (hC.2.2.2.1.trans hnowA) hC.2.2.2.2.1 hplt8 hgetn1 (haenx ▸ haddr0)
              (Or.inr ⟨hr1_st.2, rfl⟩) (hC.2.2.2.1.symm ▸ hw6)

/-- `apply6` with `some en` and `nd.NO_ACTIONS` on an already-cached nonzero address
preserves `medium`, `neighbours`, and `owed_up`. -/
theorem places_apply6_no_actions_some_fields {s s' : PLink} {now : U64} {addr : U128} {en : nd.Entry}
    {place : Nat} {row : nd.Neighbour6} (hpl : place < 8) (hget : s.nd.cache.val[place]? = some row)
    (haddr : row.address = addr) (hne0 : addr ≠ 0#u128)
    (h : discovery.Link.apply6 Effect.Places.placesMem s now addr (some en) nd.NO_ACTIONS .No = ok s') :
    s'.medium = s.medium ∧ s'.neighbours = s.neighbours ∧
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  cases (LinkEffect.apply6_effect Effect.Places.placesMem s now addr (some en) nd.NO_ACTIONS .No s').mp h with
  | unreachable _ hu _ => simp [LinkEffect.no_actions_eq] at hu
  | @kept s1 pl len hsettle hrest =>
    have hsr : s1 = s := by
      cases hsettle.routers with
      | keep => rfl
      | remove hrem _ => simp [LinkEffect.no_actions_eq] at hrem
    subst hsr
    have hpl_lt : pl.val < len.val := by
      obtain ⟨_, _, hprev⟩ := Top.places_nd_place_spec hsettle.place
      have hlen8 : len.val = 8 := by
        have hs := hsettle.size
        rw [Effect.Interface.places_cache_len_eq] at hs; obtain rfl := Library.ok_inj hs; rfl
      by_contra hge
      exact hprev hne0 place (by omega) row hget haddr
    cases hrest with
    | full _ hge _ | evictRefused _ hge _ _ _ _ _ _ _ | fresh _ hge _ _ _ => exact absurd hpl_lt (by scalar_tac)
    | update _ hplA =>
      obtain ⟨_, _, _, _, _, hkfin, _⟩ := LinkEffect.finish_apply6_writes Effect.Places.placesMem hplA.finish
      cases hplA.evict with
      | keep _ => exact ⟨hkfin.medium, hkfin.neighbours, hkfin.owed_up, hkfin.owed_up_start, hkfin.owed_up_len⟩
      | note hne _ _ _ => cases hne

/-- `Link::wrap` either changes only `neighbour_hint`, or runs `sending6` after `advance` on Ethernet. -/
theorem places_wrap_sending6_cases {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hinv : Effect.Interface.PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (hndns : s.medium = .Ethernet → ∀ n ∈ s.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale)
    (hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Effect.Places.placesMem s now req out = ok (s', out')) :
    s' = { s with neighbour_hint := s'.neighbour_hint } ∨
      ∃ (next : PLink) (a : Std.Array U8 16#usize),
        next = { s with neighbour_hint := next.neighbour_hint } ∧ next.medium = .Ethernet ∧
        PlacesSending6Keeps (LinkEffect.advancedNow next.now (Machines.callNow now))
          (core.num.U128.from_be_bytes a) (LinkEffect.advancedLink next (Machines.callNow now)) s' := by
  cases LinkEffect.wrap_to_run Effect.Places.placesMem hwrap with
  | bare _ => exact Or.inl rfl
  | unknown _ hasked => exact Or.inl (LinkEffect.destination_for_send_frame hasked)
  | @resolved _ next _ _ _ hasked hwrote =>
    have hfr := LinkEffect.destination_for_send_frame hasked
    cases LinkEffect.wrap_resolved_to_run Effect.Places.placesMem hwrote with
    | bare _ | v4 _ _ _ _ => exact Or.inl hfr
    | @v6 a _ _ _ hmed _ hwrap6 _ _ =>
      unfold Link.wrapping6 at hwrap6
      obtain ⟨sAdv, hadv, hwrap6⟩ := Library.bind_ok_inv hwrap6
      obtain ⟨_, _, hsend6⟩ := Library.bind_ok_inv hwrap6
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
      have hNextInv : Effect.Interface.PlacesLinkInv next := Top.placesLinkInv_copy (s' := next) hinv
        (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
        (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
        (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
      have hNextExt : Top.ExtraSettleInv next := by
        cases LinkEffect.destination_for_send_to_run Effect.Places.placesMem hasked with
        | kept _ _ => exact hextra
        | remembered _ _ hrem => exact Top.places_remember_neighbour_extra_inv hextra hrem
      have hAdvInv := Effect.Interface.places_advance_inv hNextInv
        (LinkEffect.advance_eq Effect.Places.placesMem next (Machines.callNow now))
      have hAdvExt := Top.places_advance_extra_inv hNextExt
        (LinkEffect.advance_eq Effect.Places.placesMem next (Machines.callNow now))
      have hs_med : s.medium = .Ethernet := (show next.medium = s.medium by rw [hfr]).symm.trans hmed
      exact Or.inr ⟨next, a, hfr, hmed, places_sending6_preserves hAdvInv hAdvExt
        (by change next.medium ≠ .Ip; rw [hmed]; simp)
        (by change ∀ n ∈ next.nd.cache.val, n.failed = true → n.entry.reach ≠ .Stale; rw [hfr]; exact hndns hs_med)
        hsend6⟩

end RouterProofs.Contained.Link

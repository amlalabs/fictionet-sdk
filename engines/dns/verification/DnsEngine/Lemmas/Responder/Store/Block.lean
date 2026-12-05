import DnsEngine.Lemmas.Responder.Store.Rows2

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-! ## `block` -/

section Block

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- `block` keeps the invariant: refused, nothing read changes; accepted,
the name is valid, no record is at or below it, and it is written past the
mark. -/
theorem block_goodW (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (nm : Slice U8) (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.block MI s nm = ok (res, s')) :
    StoreGoodW MI w config s' ∧ DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s ∧
      recordRows MI s' = recordRows MI s ∧ Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val := by
  have hsame : StoreGoodW MI w config s ∧ DnsResponderRun.zoneRows MI s = DnsResponderRun.zoneRows MI s ∧
      recordRows MI s = recordRows MI s ∧ Frame (octetsOf MI s) (octetsOf MI s) s.octets_len.val :=
    ⟨hg, rfl, rfl, ⟨hg.sizes.octets, hg.sizes.octets, rfl⟩⟩
  unfold responder.store.Server.block at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hsame
  obtain ⟨n, hv, hx⟩ := names_valid_true nm hb
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b1', hb1', hiff⟩ := any_data_below_spec MI hlaw hg nm n hv hx
  rw [hb1', ok.injEq] at hb1
  subst hb1
  cases b1'
  swap
  · simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hsame
  have hno : ¬ ∃ y ∈ (dataOf MI s).held, Dns.Name.AtOrBelow y.name n := fun hh =>
    absurd (hiff.mpr hh) (by simp)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  by_cases hfull : s.blocked_len ≥ Slice.len sl
  · simp only [hfull, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hsame
  simp only [hfull, ↓reduceIte] at h
  obtain ⟨⟨r, s1⟩, happ, h⟩ := bind_eq_ok h
  obtain ⟨t, mk, rfl, _hr2⟩ := append_spec MI hlaw.octets s s1 nm r happ; obtain ⟨hlen1, hr⟩ := _hr2
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  have hmark := hg.sizes.octets
  cases r with
  | Err e =>
    obtain ⟨-, rfl, hoq⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨good_of_octets MI hg t s.octets_len
      ⟨hmark, by rw [hoq]; exact hmark, by rw [hoq]⟩ (le_refl _) hlen1 hmark, rfl, rfl,
      ⟨hmark, by rw [hoq]; exact hmark, by rw [hoq]⟩⟩
  | Ok at_ =>
    obtain ⟨rfl, hmv, hoq⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    have hroom : s.octets_len.val + nm.length ≤ (octetsOf MI s).length := by
      have := hlen1; rw [hoq] at this
      simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
      simp only [Slice.length]; omega
    have hoq' : octetsOf MI { s with octets_len := mk, arenas := { s.arenas with octets := t } } =
        (octetsOf MI s).take s.octets_len.val ++ wireOf nm.val ++
          (octetsOf MI s).drop (s.octets_len.val + (wireOf nm.val).length) := by
      rw [hoq]; simp [wireOf, Slice.length]
    obtain ⟨hfr, hlen2, hslice⟩ := frame_of_append hoq'
      (by simp [wireOf]; exact hroom)
    simp only [wireOf, List.length_map] at hslice
    have hg1 := good_of_octets MI hg t mk hfr (by omega) hlen1 (by omega)
    obtain ⟨⟨sb, back⟩, hmb, h⟩ := bind_eq_ok h
    obtain ⟨hsb, hback⟩ := mut_ok hlaw.blocked hmb
    rw [hsl, ok.injEq] at hsb
    subst hsb
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    have hbl : s.blocked_len.val < sl.length := by
      simp only [ge_iff_le, UScalar.le_equiv, Slice.len_val, not_le] at hfull; exact hfull
    obtain ⟨s2', hs2', hs2v⟩ := Library.ok_of_spec (Slice.update_spec sl s.blocked_len
      ({ responder.BlockedRow.EMPTY with
         «name» := s.octets_len, len := Slice.len nm } : responder.BlockedRow) hbl)
    rw [hs2', ok.injEq] at hs2
    subst hs2
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    have hi2v := add_val hi2
    have hl2 : s2'.length = sl.length := by rw [hs2v]; simp [Slice.length]
    have hlist : listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst (back s2') = s2'.val :=
      listOf_ok _ _ _ (hback s2' hl2)
    have hlist0 : listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked =
        sl.val := listOf_ok _ _ _ hsl
    refine ⟨?_, rfl, rfl, hfr⟩
    have _hs1 := hg1; have _hsz := _hs1.sizes; have h1 := _hsz.sameConfig; have h2 := _hsz.payload
    have h3 := _hsz.zones; have h4 := _hsz.records; have h5 := _hsz.blocked; have h6 := _hsz.octets
    have h7 := _hsz.arenas; have hrows := _hs1.rows
    have hzrows := _hs1.zoneRowsOk; have hzones := _hs1.zones; have httl := _hs1.ttls
    have horig := _hs1.origins; have hblk := _hs1.blocked; have hapex := _hs1.apex
    have h7' : ∃ sec st, ArenasReadyAt MI { s with octets_len := mk, blocked_len := i2, arenas := { s.arenas with octets := t, blocked := back s2' } } sec st := by
      obtain ⟨sec, st, har⟩ := h7
      exact ⟨sec, st, {
        sections_ref := har.sections_ref, stage_ref := har.stage_ref,
        sections_ge := har.sections_ge, sections_le := har.sections_le,
        stage_room := har.stage_room, stage_max := har.stage_max }⟩
    refine {
      sizes := {
      sameConfig := h1,
      payload := h2,
      zones := h3,
      records := h4,
      blocked := ?_,
      octets := h6,
      arenas := h7' },
      rows := hrows,
      zoneRowsOk := hzrows,
      zones := hzones,
      ttls := httl,
      origins := horig,
      blocked := ?_,
      apex := hapex }
    · show i2.val ≤ (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst (back s2')).length
      rw [hlist]; have e1 := hl2; have e2 := hbl; simp only [Slice.length] at e1 e2
      simp at hi2v; omega
    · intro row hrow
      have hrows' : blockedRows MI { s with octets_len := mk, blocked_len := i2, arenas := { s.arenas with octets := t, blocked := back s2' } } =
          blockedRows MI s ++ [{ responder.BlockedRow.EMPTY with
                                 «name» := s.octets_len, len := Slice.len nm }] := by
        simp only [blockedRows]; rw [hlist, hlist0, hs2v, Slice.set_val_eq]
        rw [show i2.val = s.blocked_len.val + 1 by simp at hi2v; omega]
        exact take_set_succ _ _ _ hbl
      change row ∈ blockedRows MI { s with octets_len := mk, blocked_len := i2, arenas := { s.arenas with octets := t, blocked := back s2' } } at hrow
      rw [hrows', List.mem_append, List.mem_singleton] at hrow
      rcases hrow with hrow | rfl
      · exact hblk row hrow
      · refine ⟨n, ⟨hv, ?_, ?_, ?_⟩, ?_⟩
        · have := congrArg List.length hx; simp [wireOf] at this; simpa using this
        · simp only [Slice.len_val]; omega
        · show Dns.slice (octetsOf MI { s with octets_len := mk, arenas := { s.arenas with octets := t } }) s.octets_len.val (Slice.len nm).val = n.flat
          rw [← hx]; simpa [wireOf] using hslice
        · obtain ⟨-, -, -, hd⟩ := dataOf_frame MI (s := s)
            (s' := { s with octets_len := mk, arenas := { s.arenas with octets := t } }) hg rfl rfl hfr
          intro y hy hab
          exact hno ⟨y, by rw [← hd]; exact hy, hab⟩


end Block


end DnsResponderStore

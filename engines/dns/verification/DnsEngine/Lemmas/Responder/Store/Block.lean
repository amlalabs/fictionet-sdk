import DnsEngine.Lemmas.Responder.Store.Rows2
import DnsEngine.Effect.Responder.Store.Block

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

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
  have hfr0 : Frame (octetsOf MI s) (octetsOf MI s) s.octets_len.val :=
    ⟨hg.sizes.octets, hg.sizes.octets, rfl⟩
  have hsame : StoreGoodW MI w config s ∧ DnsResponderRun.zoneRows MI s = DnsResponderRun.zoneRows MI s ∧
      recordRows MI s = recordRows MI s ∧ Frame (octetsOf MI s) (octetsOf MI s) s.octets_len.val :=
    ⟨hg, rfl, rfl, hfr0⟩
  have hmark := hg.sizes.octets
  match (DnsEffect.Responder.Store.block_effect MI s nm res s').mp h with
  | .invalid .. => exact hsame
  | .hasData .. => exact hsame
  | .full .. => exact hsame
  | .noOctets (append := happ) .. =>
    obtain ⟨t, mk, rfl, ho⟩ := append_spec MI hlaw.octets s _ nm _ happ
    have hlen1 := ho.length_eq
    obtain ⟨-, rfl, hoq⟩ := ho.result
    have hfr : Frame (octetsOf MI s)
        (octetsOf MI { s with octets_len := s.octets_len, arenas := { s.arenas with octets := t } })
        s.octets_len.val := ⟨hmark, by rw [hoq]; exact hmark, by rw [hoq]⟩
    exact ⟨good_of_octets MI hg t s.octets_len hfr (le_refl _) hlen1 hmark, rfl, rfl, hfr⟩
  | .added (rows := rows) (arena := arena) (arena' := arena') (back := back) (row := row) (n := n)
      (room := room) (append := happ) (open_ := hopen) (rowName := hname) (rowLen := hlen) (write := hw)
      (count := hn) .. =>
    match room with
    | .mk (valid := hvalid) (noData := hnoData) (view := hview) (room := hfull) =>
    obtain ⟨nn, hv, hx⟩ := names_valid_true nm hvalid
    obtain ⟨b1, hb1, hiff⟩ := any_data_below_spec MI hlaw hg nm nn hv hx
    rw [hnoData, ok.injEq] at hb1
    subst hb1
    have hno : ¬ ∃ y ∈ (dataOf MI s).held, Dns.Name.AtOrBelow y.name nn := fun hh =>
      absurd (hiff.mpr hh) (by simp)
    obtain ⟨t, mk, rfl, ho⟩ := append_spec MI hlaw.octets s _ nm _ happ
    have hlen1 := ho.length_eq
    obtain ⟨rfl, hmv, hoq⟩ := ho.result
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
    obtain ⟨hsb, hback⟩ := mut_ok hlaw.blocked hopen
    rw [hview, ok.injEq] at hsb
    subst rows
    have hbl : s.blocked_len.val < arena.length := by
      simp only [ge_iff_le, UScalar.le_equiv, Slice.len_val, not_le] at hfull; exact hfull
    obtain ⟨s2, hs2, hs2v⟩ := Library.ok_of_spec (Slice.update_spec arena s.blocked_len row hbl)
    rw [hw, ok.injEq] at hs2
    subst hs2
    have hi2v := add_val hn
    have hl2 : arena'.length = arena.length := by rw [hs2v]; simp [Slice.length]
    have hlist : listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst (back arena') = arena'.val :=
      listOf_ok _ _ _ (hback arena' hl2)
    have hlist0 : listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked =
        arena.val := listOf_ok _ _ _ hview
    refine ⟨?_, rfl, rfl, hfr⟩
    obtain ⟨sec, st, har⟩ := hg1.sizes.arenas
    refine { hg1 with
      sizes := { hg1.sizes with blocked := ?_, arenas := ⟨sec, st, har.frame MI rfl rfl rfl⟩ },
      blocked := ?_ }
    · show n.val ≤ (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst (back arena')).length
      rw [hlist]; have e1 := hl2; have e2 := hbl; simp only [Slice.length] at e1 e2
      simp at hi2v; omega
    · intro b hrow
      have hrows' : blockedRows MI
            { s with octets_len := mk, blocked_len := n,
                     arenas := { s.arenas with octets := t, blocked := back arena' } } =
          blockedRows MI s ++ [row] := by
        simp only [blockedRows]; rw [hlist, hlist0, hs2v, Slice.set_val_eq]
        rw [show n.val = s.blocked_len.val + 1 by simp at hi2v; omega]
        exact take_set_succ _ _ _ hbl
      change b ∈ blockedRows MI
        { s with octets_len := mk, blocked_len := n,
                 arenas := { s.arenas with octets := t, blocked := back arena' } } at hrow
      rw [hrows', List.mem_append, List.mem_singleton] at hrow
      rcases hrow with hrow | rfl
      · exact hg1.blocked b hrow
      · refine ⟨nn, NameAt.intro (valid := hv) (len_eq := ?_) (room := ?_) (flat := ?_), ?_⟩
        · rw [hlen]; have := congrArg List.length hx; simp [wireOf] at this; simpa using this
        · rw [hname, hlen]; simp only [Slice.len_val]; omega
        · rw [hname, hlen]
          show Dns.slice (octetsOf MI { s with octets_len := mk, arenas := { s.arenas with octets := t } })
            s.octets_len.val (Slice.len nm).val = nn.flat
          rw [← hx]; simpa [wireOf] using hslice
        · obtain ⟨-, -, -, hd⟩ := dataOf_frame MI (s := s)
            (s' := { s with octets_len := mk, arenas := { s.arenas with octets := t } }) hg rfl rfl hfr
          intro y hy hab
          exact hno ⟨y, by rw [← hd]; exact hy, hab⟩

end Block


end DnsResponderStore

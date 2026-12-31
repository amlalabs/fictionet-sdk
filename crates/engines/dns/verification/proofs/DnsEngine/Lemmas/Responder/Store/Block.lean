import DnsEngine.Lemmas.Responder.Store.Rows2
import DnsEngine.Lemmas.Responder.Store.SameRoom
import DnsEngine.Effect.Responder.Store.Block

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

/-! ## `block` -/

section Block

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What `block` answers for the name `n`: there is data at or below it, or there is no room for it, or it is taken. -/
inductive BlockAnswer (s : responder.Server M Z R B O S X) (n : Dns.Name) : core.result.Result Unit responder.Refusal → Prop
  | hasData {y : Dns.RR} (mem : y ∈ (dataOf MI s).held) (below : Dns.Name.AtOrBelow y.name n) : BlockAnswer s n (.Err .Blocked)
  | noRow (full : (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked).length ≤ (blockedNames MI s).length) :
      BlockAnswer s n (.Err .NoRoom)
  | noOctets (full : (octetsOf MI s).length < s.octets_len.val + n.flat.length) : BlockAnswer s n (.Err .NoRoom)
  | taken (noData : ∀ y ∈ (dataOf MI s).held, ¬ Dns.Name.AtOrBelow y.name n) : BlockAnswer s n (.Ok ())

/-- What `block` of the name `n` leaves: the invariant, the zones and the records, and the name if it was taken. -/
structure BlockOut (w : Option Nat) (config : responder.Config) (s s' : responder.Server M Z R B O S X) (n : Dns.Name)
    (result : core.result.Result Unit responder.Refusal) : Prop where
  good : StoreGoodW MI w config s'
  zones : zoneRows MI s' = zoneRows MI s
  records : recordRows MI s' = recordRows MI s
  octets : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val
  sizes : SameSizes MI s s'
  answer : BlockAnswer MI s n result
  taken : result = .Ok () → blockedNames MI s' = blockedNames MI s ++ [n] ∧ s'.octets_len.val = s.octets_len.val + n.flat.length
  refused : ∀ why, result = .Err why → blockedNames MI s' = blockedNames MI s ∧ s'.octets_len = s.octets_len

theorem block_out (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    {nm : names.Name} {nn : Dns.Name} (named : IsName nm nn) {res : core.result.Result Unit responder.Refusal}
    (h : responder.store.Server.block MI s nm = ok (res, s')) : BlockOut MI w config s s' nn res := by
  have hmark := hg.sizes.octets
  have hsame {why} (answer : BlockAnswer MI s nn (.Err why)) : BlockOut MI w config s s nn (.Err why) :=
    { good := hg, zones := rfl, records := rfl, octets := ⟨hmark, hmark, rfl⟩, sizes := ⟨rfl, rfl, rfl, rfl, rfl⟩, answer, taken := nofun,
      refused := fun _ _ => ⟨rfl, rfl⟩ }
  have hbn : (blockedNames MI s).length = s.blocked_len.val := by
    simp only [blockedNames, blockedRows, List.length_map, List.length_take]; exact Nat.min_eq_left hg.sizes.blocked
  obtain ⟨hv, hx⟩ := named
  have h := (DnsEffect.Responder.Store.block_effect MI s nm res s').mp h
  generalize DnsEffect.Names.nameBytes nm = nm at hx h
  match h with
  | .hasData data =>
    obtain ⟨_, run, has⟩ := any_data_below_spec MI hlaw hg nm nn hv hx
    obtain ⟨_, mem, below⟩ := has.mp (DnsEffect.Lib.ok_inj (run.symm.trans data))
    exact hsame (.hasData mem below)
  | .full (view := view) (full := full) .. =>
    exact hsame (.noRow (by rw [hbn, listOf_ok _ _ _ view]; simpa [UScalar.le_equiv] using full))
  | .noOctets (append := happ) .. =>
    obtain ⟨t, mk, rfl, ho⟩ := append_spec MI hlaw.octets s _ nm _ happ
    have hlen1 := ho.length_eq
    obtain ⟨rfl, rfl, hoq⟩ := ho.result
    have hfr : Frame (octetsOf MI s)
        (octetsOf MI { s with octets_len := s.octets_len, arenas := { s.arenas with octets := t } })
        s.octets_len.val := ⟨hmark, by rw [hoq]; exact hmark, by rw [hoq]⟩
    exact { good := good_of_octets MI hg t s.octets_len hfr (le_refl _) hlen1 hmark, zones := rfl, records := rfl, octets := hfr,
            sizes := ⟨rfl, rfl, rfl, hlen1, rfl⟩, answer := .noOctets (by have := ho.full _ rfl; rw [← hx]; simpa [wireOf] using this),
            taken := nofun,
            refused := fun _ _ => ⟨blockedNames_frame MI hg rfl hfr, rfl⟩ }
  | .added (rows := rows) (arena := arena) (arena' := arena') (back := back) (row := row) (n := n)
      (room := room) (append := happ) (open_ := hopen) (rowName := hname) (rowLen := hlen) (write := hw)
      (count := hn) .. =>
    match room with
    | .mk (noData := hnoData) (view := hview) (room := hfull) =>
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
    have hrows' : blockedRows MI
          { s with octets_len := mk, blocked_len := n,
                   arenas := { s.arenas with octets := t, blocked := back arena' } } =
        blockedRows MI s ++ [row] := by
      simp only [blockedRows]; rw [hlist, hlist0, hs2v, Slice.set_val_eq]
      rw [show n.val = s.blocked_len.val + 1 by simp at hi2v; omega]
      exact take_set_succ _ _ _ hbl
    have hrow : NameAt (octetsOf MI { s with octets_len := mk, arenas := { s.arenas with octets := t } }) mk.val row.name.val row.len.val nn := by
      rw [hname, hlen]
      exact .intro hv (by rw [← hx]; simp [wireOf]) (by rw [Slice.len_val]; omega) (by rw [← hx]; simpa [wireOf] using hslice)
    have hlen0 : nn.flat.length = nm.length := by rw [← hx]; simp [wireOf]
    refine { good := ?_, zones := rfl, records := rfl, octets := hfr, sizes := ⟨rfl, rfl, ?_, hlen1, rfl⟩, answer :=
        .taken fun y mem below => hno ⟨y, mem, below⟩,
             taken := fun _ => ⟨?_, by rw [hlen0]; exact hmv⟩, refused := nofun }
    · obtain ⟨sec, st, har⟩ := hg1.sizes.arenas
      refine { hg1 with
        sizes := { hg1.sizes with blocked := ?_, arenas := ⟨sec, st, har.frame MI rfl rfl rfl⟩ },
        blocked := fun b mem => ?_ }
      · show n.val ≤ (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst (back arena')).length
        rw [hlist]; have e1 := hl2; have e2 := hbl; simp only [Slice.length] at e1 e2
        simp at hi2v; omega
      · rw [hrows', List.mem_append, List.mem_singleton] at mem
        rcases mem with mem | rfl
        · exact hg1.blocked b mem
        · refine ⟨nn, hrow, fun y hy hab => hno ⟨y, ?_, hab⟩⟩
          obtain ⟨-, -, -, hd⟩ := dataOf_frame MI (s := s)
            (s' := { s with octets_len := mk, arenas := { s.arenas with octets := t } }) hg rfl rfl hfr
          exact (congrArg (fun data => y ∈ data.held) hd).mp hy
    · show (listOf _ (back arena')).length = _
      rw [hlist, hlist0]; exact hl2
    · have old := blockedNames_frame MI (s' := { s with octets_len := mk, arenas := { s.arenas with octets := t } }) hg rfl hfr
      simp only [blockedNames] at old ⊢
      rw [hrows', List.map_append, List.map_singleton]
      exact congrArg₂ _ old (congrArg (fun n => [Option.getD n []]) (nameAt_of hrow))

end Block


end DnsResponderStore

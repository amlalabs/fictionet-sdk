import DnsEngine.Lemmas.Responder.Store.SharedCuts
import DnsEngine.Effect.Responder.Store.MirrorCut

/-! # The NS rows `mirror_cut` copies into a new zone

`Mirrored` is the store after `Server::mirror_cut` of zone `z` has passed the
rows below `i`: the rows it started with and a copy of each of `cutsTo` in
zone `z`, with the invariant but `z`'s apex NS RRs. `mirror_walk` carries it
over the walk. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- A zone holds what it held when the store has more rows of other zones. -/
theorem zoneRRs_append {s t : responder.Server M Z R B O S X} {more : List responder.RecordRow} {k : Nat}
    (hr : recordRows MI t = recordRows MI s ++ more) (hm : ∀ r ∈ more, r.zone.val ≠ k)
    (hrr : ∀ r ∈ recordRows MI s, rrOf (octetsOf MI t) r = rrOf (octetsOf MI s) r) :
    zoneRRs MI t k = zoneRRs MI s k := by
  simp only [zoneRRs]
  have hnone : more.filter (fun r => decide (r.zone.val = k)) = [] :=
    List.filter_eq_nil_iff.mpr fun r h => by simpa using hm r h
  rw [hr, List.filter_append, hnone, List.append_nil]
  exact List.filterMap_congr fun r h => hrr r (List.mem_of_mem_filter h)

/-- Row `j` of `s`, in zone `z`. -/
noncomputable def copyRow (s : responder.Server M Z R B O S X) (z : Usize) (j : Nat) : responder.RecordRow :=
  { (recordRows MI s).getD j responder.RecordRow.EMPTY with zone := z }

/-- The store `t`, started from `s`, with the rows below `i` passed. -/
structure Mirrored (config : responder.Config) (s : responder.Server M Z R B O S X) (z : Usize) (cls : U16)
    (outer : Option Usize) (on : Dns.Name) (i : Nat) (t : responder.Server M Z R B O S X) : Prop where
  good : StoreGoodW MI (some z.val) config t
  rows : recordRows MI t = recordRows MI s ++ (cutsTo MI s cls outer on i).map (copyRow MI s z)
  kept : ∃ n rs, t = { s with records_len := n, arenas := { s.arenas with records := rs } }
  cap : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t.arenas.records).length =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length

/-- Zone `z` holds the SOA RR it had and copies of NS RRs. -/
theorem Mirrored.soa_or_ns {config : responder.Config} {s t : responder.Server M Z R B O S X} {z : Usize}
    {cls : U16} {outer : Option Usize} {on : Dns.Name} {i : Nat} (hm : Mirrored MI config s z cls outer on i t)
    (hsoa : ∀ r ∈ zoneRRs MI s z.val, r.type.val = 6) :
    ∀ r ∈ zoneRRs MI t z.val, r.type.val = 6 ∨ r.type.val = 2 := by
  intro r hr
  obtain ⟨j, hj, hjz, hjr⟩ := (mem_zoneRRs MI t _ r).mp hr
  have hmem := List.getElem_mem hj
  obtain ⟨n, rs, ht⟩ := hm.kept
  rw [show octetsOf MI t = octetsOf MI s by rw [ht]; rfl] at hjr
  generalize (recordRows MI t)[j]'hj = q at hjz hjr hmem
  rw [hm.rows, List.mem_append] at hmem
  rcases hmem with hq | hq
  · obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hq
    exact Or.inl (hsoa r ((mem_zoneRRs MI s _ r).mpr ⟨j', hj', hjz, hjr⟩))
  · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hq
    obtain ⟨_, hm'⟩ := ((mem_cutsTo MI).mp hj').2
    right
    rw [(rrOf_fields hjr).1, fin16_val]
    simp only [copyRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm'.lt, Option.getD_some,
      hm'.hit.1, NS_val]

/-- The walk of `mirror_cut` for the zone `z` at `on` that holds only its SOA
RR, with room for the copies. -/
theorem mirror_walk (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hlen : (recordRows MI s).length = s.records_len.val)
    (z : Usize) (hz : z.val < (zoneRows MI s).length) (x : Slice U8) (cls : U16) (outer : Option Usize)
    (houter : outer ≠ some z) (on : Dns.Name)
    (hv : Dns.Name.Valid on)
    (hx : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ [])
    (horg : orgOf MI s z.val = on) (hcl : clOf MI s z.val = fin16 cls)
    (hsoa : ∀ r ∈ zoneRRs MI s z.val, r.type.val = 6)
    (hroom : s.records_len.val + (cutsTo MI s cls outer on s.records_len.val).length ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    {i : Usize} {t t' : responder.Server M Z R B O S X}
    (hw : DnsEffect.Responder.Store.MirrorCut MI z x cls outer s.records_len i t t')
    (hi : i.val ≤ s.records_len.val) (hm : Mirrored MI config s z cls outer on i.val t) :
    Mirrored MI config s z cls outer on s.records_len.val t' := by
  induction hw with
  | done ge => rw [show s.records_len.val = _ from Nat.le_antisymm ge hi]; exact hm
  | @next i i1 t u t' lt move succ _ ih =>
  refine ih (by omega) ?_
  have hjs : i.val < (recordRows MI s).length := by rw [hlen]; exact lt
  have hit : i.val < (recordRows MI t).length := by rw [hm.rows, List.length_append]; omega
  have hrow : (recordRows MI t)[i.val]'hit = (recordRows MI s)[i.val]'hjs := by
    rw [List.getElem_of_eq hm.rows hit]; exact List.getElem_append_left hjs
  obtain ⟨n, rs, ht⟩ := hm.kept
  have hZ : zoneRows MI t = zoneRows MI s := by rw [ht]; rfl
  have hO : octetsOf MI t = octetsOf MI s := by rw [ht]; rfl
  have hview : ∀ k, orgOf MI t k = orgOf MI s k ∧ clOf MI t k = clOf MI s k := fun k => by
    simp only [orgOf, clOf, hZ, zoneOf, hO, and_self]
  have hcut := cutMatch_kept (cls := cls) (outer := outer) (on := on) MI (s := s) (t := t)
    (by rw [hZ]) (fun k _ => hview k)
    (fun k h1 h2 => absurd h2 (by rw [hZ]; omega))
    (fun p hp => zoneRRs_append MI hm.rows (fun r hr hk => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      exact houter (hp.trans (congrArg some (UScalar.eq_of_val_eq hk.symm)))) fun r _ => by rw [hO])
    hjs hit hrow (by rw [hO])
    (by rw [← hrow, ← hZ]; exact (zone_of_row MI hm.good hit).1)
  have hshare := fun {b} => shares_cut_spec MI hlaw hm.good i (lt_records MI hm.good hit) x cls on hv hx outer b
  match move with
  | .pass (shares := shares) =>
    have hno : ¬ CutMatch MI s cls outer on i.val := fun h =>
      absurd ((hshare shares).mpr (hcut.mpr h)) (by simp)
    rw [succ]
    exact { hm with rows := by rw [cutsTo_succ_not MI hno]; exact hm.rows }
  | .copy (shares := shares) (read := read) (push := push) =>
    have hyes := (hshare shares).mp rfl
    have hsucc := cutsTo_succ_of MI (hcut.mp hyes)
    obtain ⟨y, hy⟩ := hyes
    obtain ⟨hk, hc, hs⟩ := hy.hit
    obtain ⟨_, hrec⟩ := record_ok_row MI hlaw t hm.good.sizes.records i (lt_records MI hm.good hit)
    rw [hrec, ok.injEq] at read
    subst read
    obtain ⟨y', hok⟩ := hm.good.rows _ (List.getElem_mem hit)
    obtain rfl : y' = y := Option.some.inj (hok.rr.symm.trans hy.rr)
    have hyt : y'.type.val = 2 := by rw [(rrOf_fields hok.rr).1, fin16_val, hk, NS_val]
    have hzt : z.val < (zoneRows MI t).length := by rw [hZ]; exact hz
    have hzo : (zoneOf MI t z.val ((zoneRows MI t)[z.val]'hzt)).1.origin = on := by
      rw [← orgOf_eq MI t hzt, (hview _).1, horg]
    have hbelow : Dns.Name.AtOrBelow y'.name on := by
      rcases hs with he | hi
      · exact below_of_eqv he
      · exact below_trans (below_of_eqv hi.apex) hi.inside.inside.1
    have honly := hm.soa_or_ns MI hsoa
    have hheld : y' ∈ (dataOf MI t).held := by
      simp only [dataOf, List.mem_filterMap]
      exact ⟨_, List.getElem_mem hit, hok.rr⟩
    have hfit : t.records_len.val < (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst
        t.arenas.records).length := by
      have h1 := cutsTo_length_le MI (s := s) (cls := cls) (outer := outer) (on := on)
        (show i.val + 1 ≤ s.records_len.val from lt)
      rw [hsucc, List.length_append, List.length_singleton] at h1
      rw [hm.cap, ← recordRows_length MI hm.good, hm.rows, List.length_append, List.length_map, hlen]
      omega
    have hgood := good_push_row MI hlaw hm.good { (recordRows MI t)[i.val]'hit with zone := z } y' {
        rr := (by have := hok.rr; unfold rrOf at this ⊢; exact this), owner := hok.owner, data := hok.data,
        flat := hok.flat, ttl := hok.ttl, kind := hok.kind, rdlen := hok.rdlen,
        zone := by
          rw [List.getElem?_eq_getElem hzt, Option.map_some]
          have := clOf_eq MI t hzt
          rw [(hview _).2, hcl] at this
          rw [hc, fin16_inj this] }
      hfit (newRR_ns_only honly hyt) (fun _ => by rw [hzo]; exact hbelow)
      (fun a ha hab => hm.good.ttls a ha y' hheld hab)
      (fun br hbr m hmn => by
        obtain ⟨m0, hm0, hno⟩ := hm.good.blocked br hbr
        rw [nameAt_unique hmn hm0]
        exact hno y' hheld)
      (fun _ => newDS_ns_only honly hyt) (fun a ha => (hm.good.apart a ha _ (List.getElem_mem hit)).moved _ _) push
    obtain ⟨rs', n', hu, ho⟩ := push_row_spec MI hlaw t u _ hfit push
    refine { good := hgood, rows := ?_, kept := ⟨n', rs', by rw [hu, ht]⟩, cap := ?_ }
    · rw [succ, hsucc, List.map_append, ← List.append_assoc, ← hm.rows]
      rw [hu]
      refine ho.rows_eq.trans ?_
      simp [copyRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjs, hrow]
    · rw [hu]; exact ho.length_eq.trans hm.cap

end DnsResponderStore

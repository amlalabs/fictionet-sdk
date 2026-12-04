import DnsEngine.Lemmas.Responder.Store.AddZone1

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

section AddZone
variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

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

/-- Row `j` of `s` is an NS row of CLASS `cls` owned by `on` (what
`cut_rows` counts). -/
def CutMatch (s : responder.Server M Z R B O S X) (cls : U16) (on : Dns.Name) (j : Nat) : Prop :=
  ∃ (hj : j < (recordRows MI s).length) (y : Dns.RR),
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
    ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧ ((recordRows MI s)[j]'hj).class = cls ∧
    Dns.Name.Equiv y.name on

/-- Row `j` of `s` is an NS row of CLASS `cls` of a zone other than `z`
owned by `on` (what `mirror_cut` copies into zone `z`). -/
structure MirrorMatchAt (s : responder.Server M Z R B O S X) (z : Usize) (cls : U16) (on : Dns.Name)
    (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR) : Prop where
  rr : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y
  zone_ne : ((recordRows MI s)[j]'hj).zone ≠ z
  kind_ns : ((recordRows MI s)[j]'hj).kind = responder.store.NS
  class_eq : ((recordRows MI s)[j]'hj).class = cls
  name_equiv : Dns.Name.Equiv y.name on

def MirrorMatch (s : responder.Server M Z R B O S X) (z : Usize) (cls : U16) (on : Dns.Name) (j : Nat) :
    Prop :=
  ∃ (hj : j < (recordRows MI s).length) (y : Dns.RR), MirrorMatchAt MI s z cls on j hj y

/-- The rows of `t` are those of `s` and copies into zone `z` of rows of `s`
`MirrorMatch` picks, one for each such row below `i3`, `bef` rows in all. -/
structure MirrorRowsAt (s : responder.Server M Z R B O S X) (z : Usize) (cls : U16) (on : Dns.Name)
    (t : responder.Server M Z R B O S X) (bef i3 : Nat) (L : List responder.RecordRow) : Prop where
  rows_eq : recordRows MI t = recordRows MI s ++ L
  bef_eq : bef = s.records_len.val + L.length
  copies_match : ∀ q ∈ L, ∃ j, ∃ hj : j < (recordRows MI s).length, MirrorMatch MI s z cls on j ∧
    q = { (recordRows MI s)[j] with zone := z }
  covered : ∀ j (hj : j < (recordRows MI s).length), j < i3 → MirrorMatch MI s z cls on j →
    { (recordRows MI s)[j] with zone := z } ∈ L
  length_eq : L.length = matchCount (MirrorMatch MI s z cls on) i3
  pairwise_lt : L.Pairwise (fun a b => ∃ ja jb, ∃ (hja : ja < (recordRows MI s).length) (hjb : jb < (recordRows MI s).length),
    ja < jb ∧ a = { (recordRows MI s)[ja] with zone := z } ∧ b = { (recordRows MI s)[jb] with zone := z } ∧
    MirrorMatch MI s z cls on ja ∧ MirrorMatch MI s z cls on jb)
  copies_below : ∀ q ∈ L, ∃ j, ∃ hj : j < (recordRows MI s).length, j < i3 ∧ MirrorMatch MI s z cls on j ∧
    q = { (recordRows MI s)[j] with zone := z }

def MirrorRows (s : responder.Server M Z R B O S X) (z : Usize) (cls : U16) (on : Dns.Name)
    (t : responder.Server M Z R B O S X) (bef i3 : Nat) : Prop :=
  ∃ L : List responder.RecordRow, MirrorRowsAt MI s z cls on t bef i3 L

/-- Two NS rows at `on` of CLASS `cls`, where every RR of the CLASS at or
below `on` is NS at `on`, hold no two copies of one RR: in one zone by
`Cuts.nodup`, in two zones one of them would have its origin at `on`, and its
SOA RR there. -/
theorem cutMatch_apart {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (hc : Cuts MI s) (on : Dns.Name) (cls : U16)
    (hpl : ∀ j, j < (DnsResponderRun.zoneRows MI s).length → ∀ a ∈ zoneRRs MI s j,
      a.rclass = fin16 cls → Dns.Name.AtOrBelow a.name on →
      (a.type.val = Dns.RRType.ns ∨ a.type.val = 43) ∧ Dns.Name.Equiv a.name on)
    {ja jb : Nat} (hja : ja < (recordRows MI s).length) (hjb : jb < (recordRows MI s).length) (hlt : ja < jb)
    (hca : CutMatch MI s cls on ja) {x y : Dns.RR}
    (hx : x ∈ rrOf (octetsOf MI s) ((recordRows MI s)[ja]'hja))
    (hy : y ∈ rrOf (octetsOf MI s) ((recordRows MI s)[jb]'hjb)) : ¬ Dns.SameRR x y := by
  intro hxy
  have hB := base_of MI hg
  have hzone : ∀ j (hj : j < (recordRows MI s).length),
      ((recordRows MI s)[j]'hj).zone.val < (DnsResponderRun.zoneRows MI s).length := by
    intro j hj
    obtain ⟨xa, hxa⟩ := hg.rows _ (List.getElem_mem hj)
    have hz := hxa.zone
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hz
    simp at hz
  have hka := hzone ja hja
  have hkb := hzone jb hjb
  have hxm : x ∈ zoneRRs MI s ((recordRows MI s)[ja]'hja).zone.val := (mem_zoneRRs MI s _ x).mpr ⟨ja, hja, rfl, hx⟩
  have hym : y ∈ zoneRRs MI s ((recordRows MI s)[jb]'hjb).zone.val := (mem_zoneRRs MI s _ y).mpr ⟨jb, hjb, rfl, hy⟩
  by_cases hk : ((recordRows MI s)[ja]'hja).zone.val = ((recordRows MI s)[jb]'hjb).zone.val
  · have hnd := hc.nodup _ hka
    simp only [zoneRRs] at hnd
    rw [List.pairwise_filterMap, List.pairwise_filter, List.pairwise_iff_getElem] at hnd
    exact hnd ja jb hja hjb hlt (by simp) (by simp [hk]) x hx y hy hxy
  · obtain ⟨hja', x', hx', _hr6⟩ := hca; obtain ⟨-, hxc, hxo⟩ := _hr6
    have hxx : x' = x := Option.some.inj (hx'.symm.trans hx)
    subst hxx
    have hxcl : x'.rclass = fin16 cls := by rw [(rrOf_fields hx').2.1, hxc]
    have key : ∀ k (hk : k < (DnsResponderRun.zoneRows MI s).length), clOf MI s k = x'.rclass →
        Dns.Name.Equiv x'.name (orgOf MI s k) → False := by
      intro k hk hkc he
      obtain ⟨a, ha, hae, hat⟩ := hB.soa k hk
      have hac : a.rclass = fin16 cls := by rw [(hB.inZone k hk a ha).1, hkc, hxcl]
      have hab : Dns.Name.AtOrBelow a.name on :=
        DnsResponderStoreShare.below_eqv (eqv_trans hae (eqv_trans (eqv_symm he) hxo))
      have := (hpl k hk a ha hac hab).1
      rw [hat] at this
      simp [Dns.RRType.ns, Dns.RRType.soa] at this
    rcases DnsResponderStoreShare.holder_at hB hc.share.owned hka hkb hk hxm hym hxy.1.1 hxy.1.2.1 with h | h
    · exact key _ hka (hB.inZone _ hka x' hxm).1.symm h
    · exact key _ hkb ((hB.inZone _ hkb y hym).1.symm.trans hxy.1.2.1.symm) h

/-- `cut_rows_loop` counts the rows `CutMatch` picks. -/
theorem cut_rows_count (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (x : Slice U8) (on : Dns.Name) (hv : Dns.Name.Valid on)
    (hx : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ [])
    (cls : U16) :
    ∀ k (n i r : Usize), s.records_len.val - i.val ≤ k → i.val ≤ s.records_len.val →
      responder.store.Server.cut_rows_loop MI s x cls n i = ok r →
      r.val + matchCount (CutMatch MI s cls on) i.val =
        n.val + matchCount (CutMatch MI s cls on) s.records_len.val := by
  intro k
  induction k with
  | zero =>
    intro n i r hk hle h
    rw [responder.store.Server.cut_rows_loop] at h
    have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    have e : i.val = s.records_len.val := by omega
    rw [e]
  | succ k ih =>
    intro n i r hk hle h
    rw [responder.store.Server.cut_rows_loop] at h
    by_cases hlt : i < s.records_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      have e : i.val = s.records_len.val := by simp only [UScalar.lt_equiv, not_lt] at hlt; omega
      rw [e]
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, b, _hr5⟩ := owned_by_spec MI hlaw hg i hi x 0#usize on [] hv hx
    obtain ⟨hrec, hy, hown, hbv⟩ := _hr5
    simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1e : i1.val = i.val + 1 := by have h' := add_val hi1; simp at h'; omega
    have hrec' := ih n1 i1 r (by omega) (by omega) h
    rw [hi1e] at hrec'
    split at hn1
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨b', hb', hn1⟩ := bind_eq_ok hn1
      rw [hown, ok.injEq] at hb'
      subst hb'
      split at hn1
      · rename_i hbt
        have hm : CutMatch MI s cls on i.val := ⟨hil, y, hy.rr, ⟨hc.1, hc.2, hbv.mp hbt⟩⟩
        have e := add_val hn1
        simp at e
        rw [matchCount_succ_pos _ _ hm] at hrec'
        omega
      · rename_i hbf
        rw [ok.injEq] at hn1
        have hm : ¬ CutMatch MI s cls on i.val := by
          rintro ⟨hj', y', hy', ⟨-, -, he⟩⟩
          rw [hy.rr, Option.some.injEq] at hy'
          rw [← hy'] at he
          exact hbf (hbv.mpr he)
        rw [matchCount_succ_neg _ _ hm, ← hn1] at hrec'
        exact hrec'
    · rename_i hc
      rw [ok.injEq] at hn1
      have hm : ¬ CutMatch MI s cls on i.val := by
        rintro ⟨hj', y', -, ⟨hk', hc', -⟩⟩
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hk', hc'⟩
      rw [matchCount_succ_neg _ _ hm, ← hn1] at hrec'
      exact hrec'

/-- `zone_place_ok` accepting: every zone of the CLASS with the origin at or
below its own has a cut at or above it (the closest such zone delegates the
origin, `cut_of`; a zone above that one has a cut above the closest zone's
origin, `NestedV`). -/
theorem zone_place_ok_place (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hn : DnsResponderStoreShare.NestedV (DnsResponderRun.zoneRows MI s).length (orgOf MI s) (clOf MI s)
      (cutsAt MI s))
    (origin : Slice U8) (cls : U16) (on : Dns.Name) (hv : Dns.Name.Valid on) (hx : wireOf origin.val = on.flat)
    (h : responder.store.Server.zone_place_ok MI s origin cls = ok (.Ok ())) :
    ∀ i, i < (DnsResponderRun.zoneRows MI s).length → clOf MI s i = fin16 cls →
      Dns.Name.AtOrBelow on (orgOf MI s i) → ∃ c ∈ cutsAt MI s i, Dns.Name.AtOrBelow on c := by
  have hy0 : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      on.flat ++ [] := by simpa [wireOf] using hx
  have hB := base_of MI hg
  have hlen := zoneRows_length MI hg
  unfold responder.store.Server.zone_place_ok at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hbz := best_zone_max MI hlaw hg origin 0#usize on [] hv hy0 cls (s.zones_len.val + 1) none 0#usize
    0#usize o (by omega) (by simp) (fun _ j hj => by simp at hj) ho
  intro i hi hci hoi
  cases o with
  | none => exact absurd hoi (hbz.2 rfl i hi hci)
  | some p =>
    obtain ⟨hpl, hpc, hpn, hpmax⟩ := hbz.1 p rfl
    have hpcut : ∃ c ∈ cutsAt MI s p.val, Dns.Name.AtOrBelow on c := by
      simp only at h
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨zr, -, h⟩ := bind_eq_ok h
      obtain ⟨c, -, h⟩ := bind_eq_ok h
      split at h
      · simp at h
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      split at h
      · rename_i hdt
        cases o2 with
        | none =>
          have : d = false := by simpa using hd.symm
          rw [this] at hdt
          cases hdt
        | some q =>
          have hpv : p.val < s.zones_len.val := by rw [← hlen]; exact hpl
          obtain ⟨hpl', hzp⟩ := zone_view MI hlaw hg p hpv
          obtain ⟨onp, honp⟩ := (hg.zoneRowsOk p.val hpl).origin
          unfold responder.store.Server.cut_of at ho2
          rw [hzp, bind_ok] at ho2
          obtain ⟨⟨hj, y, _hcc⟩, -⟩ := cut_of_loop_spec MI hlaw hg p origin 0#usize on []
            hv hy0 _ _ onp honp (s.records_len.val + 1) none 0#usize 0#usize _ (by omega) (by simp)
            (fun _ j hj => by simp at hj) ho2 q rfl
          have hy := _hcc.rr; have hyz := _hcc.zone_eq; have hyk := _hcc.kind_ns
          have hyb := _hcc.below_origin; have hyn := _hcc.ne_origin; have hny := _hcc.above_name
          have hyp : y ∈ zoneRRs MI s p.val := (mem_zoneRRs MI s _ y).mpr ⟨q.val, hj, by rw [hyz], hy⟩
          have hyt : y.type.val = Dns.RRType.ns := by
            rw [(rrOf_fields hy).1, fin16_val, hyk, NS_val]; rfl
          obtain ⟨c, hc, hyc⟩ := (cutsOf_props onp (zoneRRs MI s p.val)).2.2 y hyp hyt hyb hyn
          refine ⟨c, ?_, DnsResponderStoreShare.below_tr hny hyc⟩
          rw [cutsAt_of MI s hpl, orgOf_nameAt MI s hpl honp]
          exact hc
      · simp at h
    by_cases hip : i = p.val
    · rw [hip]; exact hpcut
    · rcases DnsResponderStoreShare.below_total hoi hpn with hb | hb
      · exact absurd (DnsResponderStoreShare.below_of_length hb (hpmax i hi hci hoi))
          (hB.distinct i p.val hi hpl hip (hci.trans hpc.symm))
      · obtain ⟨c, hc, hpc'⟩ := hn i p.val hi hpl hip (hci.trans hpc.symm) hb
        exact ⟨c, hc, DnsResponderStoreShare.below_tr hpn hpc'⟩

/-- What `mirror_cut` keeps of the store `s` it starts from: everything but
the record rows past the first `B1` and the record count, which only grows. -/
structure MirrorKept (s t : responder.Server M Z R B O S X) (B1 : Nat) : Prop where
  zones : t.arenas.zones = s.arenas.zones
  blocked : t.arenas.blocked = s.arenas.blocked
  octets : t.arenas.octets = s.arenas.octets
  stage : t.arenas.stage = s.arenas.stage
  sections : t.arenas.sections = s.arenas.sections
  length : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t.arenas.records).length =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length
  pre : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t.arenas.records).take B1 =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).take B1
  count : B1 ≤ t.records_len.val

/-- `mirror_cut_loop` from the store `s`, zone `z` and its row `zr`: every
row it copies into zone `z` is an NS row of another zone owned by `z`'s
origin, so the invariant (but `z`'s apex NS RRs) holds after each copy. -/
theorem mirror_loop_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    (s : responder.Server M Z R B O S X) (z : Usize) (zr : responder.ZoneRow)
    (hzr : responder.store.Server.zone MI s z = ok zr) (hzl : z.val < s.zones_len.val)
    (on : Dns.Name) (hon : NameAt (octetsOf MI s) s.octets_len.val zr.origin.val zr.origin_len.val on)
    (hlenS : (recordRows MI s).length = s.records_len.val)
    (hroomS : s.records_len.val + matchCount (MirrorMatch MI s z zr.class on) s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length) :
    ∀ k (bef : Usize) (a : responder.Arenas M Z R B O S X) (i3 : Usize)
      (r : Usize × responder.Arenas M Z R B O S X),
      s.records_len.val - i3.val ≤ k →
      StoreGoodW MI (some z.val) config { s with records_len := bef, arenas := a } →
      MirrorKept MI s { s with records_len := bef, arenas := a } s.records_len.val →
      MirrorRows MI s z zr.class on { s with records_len := bef, arenas := a } bef.val i3.val →
      i3.val ≤ s.records_len.val →
      responder.store.Server.mirror_cut_loop MI s.zones_len bef s.blocked_len s.octets_len s.config a
        s.scratch z s.records_len zr.origin zr.class i3 = ok r →
      StoreGoodW MI (some z.val) config { s with records_len := r.1, arenas := r.2 } ∧
        MirrorKept MI s { s with records_len := r.1, arenas := r.2 } s.records_len.val ∧
        MirrorRows MI s z zr.class on { s with records_len := r.1, arenas := r.2 } r.1.val
          s.records_len.val := by
  intro k
  induction k with
  | zero =>
    intro bef a i3 r hk hg hkm hmr hi3le h
    rw [responder.store.Server.mirror_cut_loop] at h
    have : ¬ i3 < s.records_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    have e : i3.val = s.records_len.val := by omega
    rw [e] at hmr
    exact ⟨hg, hkm, hmr⟩
  | succ k ih =>
    intro bef a i3 r hk hg hkm hmr hi3le h
    rw [responder.store.Server.mirror_cut_loop] at h
    by_cases hlt : i3 < s.records_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      have e : i3.val = s.records_len.val := by simp only [UScalar.lt_equiv, not_lt] at hlt; omega
      rw [e] at hmr
      exact ⟨hg, hkm, hmr⟩
    simp only [hlt, ↓reduceIte] at h
    set σ : responder.Server M Z R B O S X := { s with records_len := bef, arenas := a } with hσ
    have hi3 : i3.val < σ.records_len.val := by
      have := hkm.count
      have e : σ.records_len = bef := rfl
      rw [e] at this
      simp only [UScalar.lt_equiv] at hlt; show i3.val < bef.val; omega
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i3 hi3
    have hi3s : i3.val < s.records_len.val := by simpa using hlt
    have hjs : i3.val < (recordRows MI s).length := by rw [hlenS]; exact hi3s
    have hσo : octetsOf MI σ = octetsOf MI s := by
      show wireOf (listOf _ a.octets) = wireOf (listOf _ s.arenas.octets)
      rw [show a.octets = s.arenas.octets from hkm.octets]
    obtain ⟨L, hmra⟩ := hmr
    have hL := hmra.rows_eq; have hbefL := hmra.bef_eq; have hLc := hmra.copies_match
    have hLcov := hmra.covered; have hLn := hmra.length_eq; have hLp := hmra.pairwise_lt
    have hLb := hmra.copies_below
    have hrowσ : (recordRows MI σ)[i3.val]'hil = (recordRows MI s)[i3.val]'hjs := by
      rw [List.getElem_of_eq hL hil]
      exact List.getElem_append_left hjs
    have hrrs : rrOf (octetsOf MI s) ((recordRows MI s)[i3.val]'hjs) = some y := by
      rw [← hrowσ, ← hσo]; exact hy.rr
    obtain ⟨row, hrow, h⟩ := bind_eq_ok h
    have hrow' : row = (recordRows MI σ)[i3.val]'hil := by
      have : responder.store.Server.record MI σ i3 = ok row := hrow
      rw [hrec, ok.injEq] at this; exact this.symm
    subst hrow'
    obtain ⟨⟨i4, a1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i5, hi5, hnx⟩ := bind_eq_ok h
    have hi5v := add_val hi5
    -- the state goes on with no copy
    have hi5e : i5.val = i3.val + 1 := by have h' := hi5v; simp at h'; omega
    have hstay : i4 = bef → a1 = a → ¬ MirrorMatch MI s z zr.class on i3.val →
        StoreGoodW MI (some z.val) config { s with records_len := r.1, arenas := r.2 } ∧
          MirrorKept MI s { s with records_len := r.1, arenas := r.2 } s.records_len.val ∧
          MirrorRows MI s z zr.class on { s with records_len := r.1, arenas := r.2 } r.1.val
            s.records_len.val := by
      intro e1 e2 hnm; subst e1; subst e2
      refine ih i4 a1 i5 r (by omega) hg hkm ⟨L, {
        rows_eq := hL, bef_eq := hbefL, copies_match := hLc,
        covered := fun j hj hj5 hmj => ?_, length_eq := ?_, pairwise_lt := hLp,
        copies_below := fun q hq => ?_ }⟩ (by omega) hnx
      · by_cases hji : j = i3.val
        · rw [hji] at hmj; exact absurd hmj hnm
        · exact hLcov j hj (by omega) hmj
      · rw [hi5e, matchCount_succ_neg _ _ hnm]; exact hLn
      · obtain ⟨j, hj, hji, _hr4⟩ := hLb q hq; obtain ⟨hmj, he⟩ := _hr4
        exact ⟨j, hj, by omega, ⟨hmj, he⟩⟩
    -- zone `z` as the state reads it
    have hzσ : responder.store.Server.zone MI σ z = ok zr := by
      have e : responder.store.Server.zone MI σ z = responder.store.Server.zone MI s z := by
        unfold responder.store.Server.zone
        rw [show σ.arenas.zones = s.arenas.zones from hkm.zones]
      rw [e]; exact hzr
    have hzlσ : z.val < σ.zones_len.val := hzl
    obtain ⟨hzl', hzv⟩ := zone_view MI hlaw hg z hzlσ
    rw [hzσ, ok.injEq] at hzv
    obtain ⟨on2, hon2⟩ := (hg.zoneRowsOk z.val hzl').origin
    rw [← hzv] at hon2
    have hon2e : on2 = on := by
      have h' := hon2
      rw [hσo] at h'
      exact nameAt_unique h' hon
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw σ
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨hcz, hck⟩, hcc⟩ := hc
      obtain ⟨o1, ho1, hp⟩ := bind_eq_ok hp
      have ho1' : o1 = oc := by
        have : responder.store.Server.octets MI σ = ok o1 := ho1
        rw [hoc, ok.injEq] at this; exact this.symm
      subst ho1'
      obtain ⟨sn, hsn, hsnv⟩ := DnsEngineNames.zones_same_name_rfc o1 o1 _ zr.origin y.name on2 _ _
        hy.owner.1 hon2.1 (drop_of_nameAt o1 hov hy.owner) (drop_of_nameAt o1 hov hon2)
      obtain ⟨b, hb, hp⟩ := bind_eq_ok hp
      rw [hsn, ok.injEq] at hb
      subst hb
      cases sn with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
        refine hstay hp.1.symm hp.2.symm ?_
        rintro ⟨hj', y', _hs3⟩; have hy' := _hs3.rr; have he' := _hs3.name_equiv
        rw [hrrs, Option.some.injEq] at hy'
        rw [← hy', ← hon2e] at he'
        exact absurd (hsnv.mpr he') (by simp)
      | true =>
      simp only [↓reduceIte] at hp
      obtain ⟨s1, hs1, hp⟩ := bind_eq_ok hp
      obtain ⟨⟨i6, t⟩, hpt, hp⟩ := bind_eq_ok hp
      change ok (i6, { a with records := t }) = ok (i4, a1) at hp
      rw [ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hs1l := listOf_ok _ _ _ hs1
      split at hpt
      swap
      · exfalso
        rename_i hnroom
        apply hnroom
        have hm3 : MirrorMatch MI s z zr.class on i3.val :=
          ⟨hjs, y, {
            rr := hrrs, zone_ne := by rw [← hrowσ]; exact hcz,
            kind_ns := by rw [← hrowσ]; exact hck, class_eq := by rw [← hrowσ]; exact hcc,
            name_equiv := by rw [← hon2e]; exact hsnv.mp rfl }⟩
        have hc1 := matchCount_succ_pos (MirrorMatch MI s z zr.class on) i3.val hm3
        have hc2 := matchCount_mono (MirrorMatch MI s z zr.class on) (i3.val + 1) s.records_len.val
          (by omega)
        have hlen1 : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst a.records).length =
            (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := hkm.length
        rw [hs1l] at hlen1
        have : bef.val < s1.val.length := by omega
        simpa [Slice.length] using this
      rename_i hroomc
      obtain ⟨⟨s2, back⟩, hm, hpt⟩ := bind_eq_ok hpt
      obtain ⟨hm1, hm2⟩ := mut_ok hlaw.records hm
      have hs12 : s2 = s1 := by rw [hs1, ok.injEq] at hm1; exact hm1.symm
      subst hs12
      obtain ⟨s3, hs3, hpt⟩ := bind_eq_ok hpt
      obtain ⟨i7, hi7, hpt⟩ := bind_eq_ok hpt
      rw [ok.injEq, Prod.mk.injEq] at hpt
      obtain ⟨rfl, rfl⟩ := hpt
      have hbl : bef.val < s2.length := by simpa using hroomc
      obtain ⟨s3', hs3', hs3v⟩ := Library.ok_of_spec (Slice.update_spec s2 bef
        { ((recordRows MI σ)[i3.val]'hil) with zone := z } hbl)
      rw [hs3', ok.injEq] at hs3
      subst hs3
      have hi7v : i7.val = bef.val + 1 := by have := add_val hi7; simpa using this
      have hl3 : s3'.length = s2.length := by rw [hs3v]; simp [Slice.length]
      have hlist3 := listOf_ok _ _ _ (hm2 s3' hl3)
      -- the copied row and its RR
      set row' : responder.RecordRow := { ((recordRows MI σ)[i3.val]'hil) with zone := z } with hrow'
      have hrr' : rrOf (octetsOf MI σ) row' = some y := by
        have := hy.rr; unfold rrOf at this ⊢; exact this
      have hyt : y.type.val = 2 := by
        rw [(rrOf_fields hy.rr).1, fin16_val, hck, NS_val]
      have heq : Dns.Name.Equiv on2 y.name := eqv_symm (hsnv.mp rfl)
      have hzoσ : (zoneOf MI σ z.val ((DnsResponderRun.zoneRows MI σ)[z.val]'hzl')).1.origin = on2 := by
        rw [← hzv]; simp only [zoneOf, nameAt_of hon2]; rfl
      have hrules : RulesSans ⟨on2, cutsOf on2 (zoneRRs MI σ z.val)⟩
          (fin16 ((DnsResponderRun.zoneRows MI σ)[z.val]'hzl').class) (zoneRRs MI σ z.val) := by
        have := hg.zones _ (zoneOf_mem MI σ z.val hzl')
        simp only [zoneOf] at this
        rw [← hzv] at this ⊢
        simp only [nameAt_of hon2] at this
        exact this
      have hrowok : RowOk (octetsOf MI σ) σ.octets_len.val (DnsResponderRun.zoneRows MI σ) row' y := by
        refine {
          rr := hrr',
          owner := hy.owner,
          data := hy.data,
          flat := hy.flat,
          zone := ?_,
          ttl := hy.ttl,
          kind := hy.kind,
          rdlen := hy.rdlen }
        show ((DnsResponderRun.zoneRows MI σ)[z.val]?).map responder.ZoneRow.class =
          some ((recordRows MI σ)[i3.val]'hil).class
        rw [List.getElem?_eq_getElem hzl', Option.map_some, ← hzv, hcc]
      have hroom' : σ.records_len.val <
          (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst σ.arenas.records).length := by
        show bef.val < _; rw [show σ.arenas.records = a.records from rfl, hs1l]; exact hbl
      have hheld : y ∈ (dataOf MI σ).held := by
        simp only [dataOf, List.mem_filterMap]
        exact ⟨_, List.getElem_mem hil, hy.rr⟩
      have hg' := good_pushed MI hg row' y hrowok hroom'
        (by
          show NewRR (zoneRRs MI σ z.val) y
          exact newRR_ns on2 _ _ hrules y hyt (Or.inl heq))
        (by
          intro hz'
          show Dns.Name.AtOrBelow y.name (zoneOf MI σ z.val ((DnsResponderRun.zoneRows MI σ)[z.val]'hz')).1.origin
          rw [hzoσ]; exact below_of_eqv (eqv_symm heq))
        (fun a ha hab => hg.ttls a ha y hheld hab)
        (by
          intro br hbr m hm
          obtain ⟨m0, hm0, hno⟩ := hg.blocked br hbr
          rw [nameAt_unique hm hm0]
          exact hno y hheld)
        (by
          intro hz'
          show NewDS (zoneOf MI σ z.val ((DnsResponderRun.zoneRows MI σ)[z.val]'hz')).1.origin
            (zoneRRs MI σ z.val) y
          rw [hzoσ]
          exact newDS_ns on2 _ _ hrules y hyt (Or.inl heq))
        (back s3') i7 rfl hi7v
        (by
          rw [hlist3]
          show s3'.val.length = (listOf _ a.records).length
          rw [hs1l]; simpa [Slice.length] using hl3)
        (by
          rw [hlist3, hs3v, Slice.set_val_eq, hi7v, take_set_succ _ _ _ hbl]
          congr 1
          show s2.val.take bef.val = (listOf _ a.records).take bef.val
          rw [hs1l])
      have hm3 : MirrorMatch MI s z zr.class on i3.val :=
        ⟨hjs, y, {
          rr := hrrs, zone_ne := by rw [← hrowσ]; exact hcz,
          kind_ns := by rw [← hrowσ]; exact hck, class_eq := by rw [← hrowσ]; exact hcc,
          name_equiv := by rw [← hon2e]; exact eqv_symm heq }⟩
      have hrows' : recordRows MI { s with records_len := i7, arenas := { a with records := back s3' } } =
          recordRows MI σ ++ [row'] := by
        show (listOf _ (back s3')).take i7.val = _
        rw [hlist3, hs3v, Slice.set_val_eq, hi7v, take_set_succ _ _ _ hbl]
        congr 1
        show s2.val.take bef.val = (listOf _ a.records).take bef.val
        rw [hs1l]
      have hmr' : MirrorRows MI s z zr.class on { s with records_len := i7, arenas := { a with records := back s3' } }
          i7.val i5.val := by
        have hlenL : (L ++ [row']).length = L.length + 1 := by simp
        have hc1 := matchCount_succ_pos (MirrorMatch MI s z zr.class on) i3.val hm3
        refine ⟨L ++ [row'], {
          rows_eq := by rw [hrows', hL, List.append_assoc], bef_eq := by omega,
          copies_match := fun q hq => ?_, covered := fun j hj hj5 hmj => ?_,
          length_eq := by rw [hi5e]; omega, pairwise_lt := ?_, copies_below := fun q hq => ?_ }⟩
        · rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · exact hLc q hq
          · refine ⟨i3.val, hjs, hm3, ?_⟩
            rw [hq, hrow', hrowσ]
        · rw [List.mem_append, List.mem_singleton]
          by_cases hji : j = i3.val
          · right
            subst hji
            rw [hrow', hrowσ]
          · left
            exact hLcov j hj (by omega) hmj
        · rw [List.pairwise_append]
          refine ⟨hLp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb
          obtain ⟨j, hj, hji, _hr2⟩ := hLb a ha; obtain ⟨hmj, he⟩ := _hr2
          exact ⟨j, i3.val, hj, ⟨hjs, hji, he, ⟨by rw [hb, hrow', hrowσ], hmj, hm3⟩⟩⟩
        · rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · obtain ⟨j, hj, hji, _hr1⟩ := hLb q hq; obtain ⟨hmj, he⟩ := _hr1
            exact ⟨j, hj, by omega, ⟨hmj, he⟩⟩
          · exact ⟨i3.val, hjs, by omega, ⟨hm3, by rw [hq, hrow', hrowσ]⟩⟩
      refine ih i7 { a with records := back s3' } i5 r (by omega) hg' ?_ hmr' (by omega) hnx
      refine {
        zones := hkm.zones,
        blocked := hkm.blocked,
        octets := hkm.octets,
        stage := hkm.stage,
        sections := hkm.sections,
        length := ?_,
        pre := ?_,
        count := ?_ }
      · show (listOf _ (back s3')).length = _
        rw [hlist3, ← hkm.length]; show s3'.val.length = (listOf _ a.records).length
        rw [hs1l]; simpa [Slice.length] using hl3
      · show (listOf _ (back s3')).take s.records_len.val = _
        rw [hlist3, hs3v, Slice.set_val_eq, List.take_set_of_le (by have := hkm.count; exact this)]
        rw [← hs1l]; exact hkm.pre
      · show s.records_len.val ≤ i7.val
        have := hkm.count
        have e : σ.records_len = bef := rfl
        rw [e] at this
        omega
    · rename_i hc
      rw [ok.injEq, Prod.mk.injEq] at hp
      refine hstay hp.1.symm hp.2.symm ?_
      rintro ⟨hj', y', hmm⟩
      have h1 := hmm.zone_ne; have h2 := hmm.kind_ns; have h3 := hmm.class_eq
      rw [← hrowσ] at h1 h2 h3
      apply hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨⟨h1, h2⟩, h3⟩


end AddZone

end DnsResponderStore

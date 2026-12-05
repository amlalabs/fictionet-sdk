import DnsEngine.Lemmas.Responder.Store.AddRecord2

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

/-! ## `add_zone` -/

section AddZone

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The invariant holds of a state that reads the same: the same rows in use,
the same arena lengths, counts and configuration, the octets kept below the
mark, and stage and sections of the same lengths. -/
theorem good_of_view {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hcfg : s'.config = s.config)
    (hzr : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
    (hrr : recordRows MI s' = recordRows MI s) (hbr : blockedRows MI s' = blockedRows MI s)
    (hzl : s'.zones_len = s.zones_len) (hrl : s'.records_len = s.records_len)
    (hbl : s'.blocked_len = s.blocked_len) (hol : s'.octets_len = s.octets_len)
    (hzn : (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s'.arenas.zones).length =
      (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (hrn : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s'.arenas.records).length =
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (hbn : (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s'.arenas.blocked).length =
      (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked).length)
    (hf : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val)
    (hon : (octetsOf MI s').length = (octetsOf MI s).length)
    (hst : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st' ∧
        st'.length = st.length)
    (hsec : s'.arenas.sections = s.arenas.sections) :
    StoreGoodW MI w config s' := by
  obtain ⟨-, -, hzo, hd⟩ := dataOf_frame MI hg hzr hrr hf
  have _hs6 := hg
  have _hsz := _hs6.sizes; have h1 := _hsz.sameConfig; have h2 := _hsz.payload
  have h3 := _hsz.zones; have h4 := _hsz.records; have h5 := _hsz.blocked; have h6 := _hsz.octets
  obtain ⟨sec, st, _har⟩ := _hsz.arenas
  have hsec0 := _har.sections_ref; have hst0 := _har.stage_ref; have h7 := _har.sections_ge
  have h8 := _har.sections_le; have h9 := _har.stage_room; have hhead := _har.stage_max
  have hrows := _hs6.rows; have hzrows := _hs6.zoneRowsOk; have hzones := _hs6.zones
  have httl := _hs6.ttls; have horig := _hs6.origins; have hblk := _hs6.blocked; have hapex := _hs6.apex
  obtain ⟨st', hst', hstl⟩ := hst st hst0
  refine {
    sizes := {
    sameConfig := (by rw [hcfg]; exact h1),
    payload := h2,
    zones := (by rw [hzl, hzn]; exact h3),
    records := (by rw [hrl, hrn]; exact h4),
    blocked := (by rw [hbl, hbn]; exact h5),
    octets := (by rw [hol, hon]; exact h6),
    arenas := ⟨sec, st', {
        sections_ref := (by rw [hsec]; exact hsec0),
        stage_ref := hst',
        sections_ge := h7,
        sections_le := h8,
        stage_room := (by rw [hon, hstl]; exact h9),
        stage_max := (by rw [hstl]; exact hhead) }⟩ },
    rows := ?_,
    zoneRowsOk := ?_,
    zones := ?_,
    ttls := ?_,
    origins := ?_,
    blocked := ?_,
    apex := ?_ }
  · intro r hr
    rw [hrr] at hr
    obtain ⟨x, hx⟩ := hrows r hr
    rw [hzr, hol]
    exact ⟨x, rowOk_frame hx hf (le_refl _)⟩
  · intro z hz
    simp only [hzr] at hz ⊢
    obtain ⟨⟨o, ho⟩, hc, hsoa⟩ := hzrows z hz
    rw [hrr, hol]
    exact ⟨⟨o, nameAt_frame ho hf (le_refl _)⟩, hc, hsoa⟩
  · rw [hd]; exact hzones
  · rw [hd]; exact httl
  · intro i j hi hj hij hc
    simp only [hzr] at hi hj hc ⊢
    rw [hzo i _ (List.getElem_mem hi), hzo j _ (List.getElem_mem hj)]
    exact horig i j hi hj hij hc
  · intro b hb
    rw [hbr] at hb
    obtain ⟨m, hm, hno⟩ := hblk b hb
    exact ⟨m, by rw [hol]; exact nameAt_frame hm hf (le_refl _), by rw [hd]; exact hno⟩
  · intro p hp hw
    simp only [hzr] at hp ⊢
    rw [hzo p _ (List.getElem_mem hp)]
    exact hapex p hp hw

/-- With no zone skipped, `data_below` ignores NS and DS rows owned by the name. -/
theorem data_below_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (a : Usize) (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hy0 : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ b, responder.store.Server.data_below MI s x a cls none true = ok b ∧
      (b = false → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).class = cls → Dns.Name.AtOrBelow y.name n →
        (((recordRows MI s)[j]'hj).kind = responder.store.NS ∨
          ((recordRows MI s)[j]'hj).kind = responder.store.DS) ∧ Dns.Name.Equiv y.name n) := by
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨b, hb, hiff⟩ := scan_true s.records_len.val
    (responder.store.Server.data_below_loop MI s x a cls none true)
    (fun j => ∃ h : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'h) = some y ∧
      ((recordRows MI s)[j]'h).class = cls ∧ Dns.Name.AtOrBelow y.name n ∧
      ¬ ((((recordRows MI s)[j]'h).kind = responder.store.NS ∨
          ((recordRows MI s)[j]'h).kind = responder.store.DS) ∧ Dns.Name.Equiv y.name n))
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      have hlt : i < s.records_len := by simpa using hi
      have hf : responder.store.Server.data_below_loop MI s x a cls none true i =
          (if (true && decide (((recordRows MI s)[i.val]'hil).class = cls)) = true then (do
            let o ← responder.store.Server.octets MI s
            let b ← zones.below o ((recordRows MI s)[i.val]'hil).owner x a
            if b = true then (do
              let b1 ← zones.same_name o ((recordRows MI s)[i.val]'hil).owner x a
              if (true && ((decide (((recordRows MI s)[i.val]'hil).kind = responder.store.NS) ||
                decide (((recordRows MI s)[i.val]'hil).kind = responder.store.DS)) && b1)) = true
              then (do
                let i1 ← i + 1#usize
                responder.store.Server.data_below_loop MI s x a cls none true i1)
              else ok true)
            else (do
              let i1 ← i + 1#usize
              responder.store.Server.data_below_loop MI s x a cls none true i1))
          else (do
            let i1 ← i + 1#usize
            responder.store.Server.data_below_loop MI s x a cls none true i1)) := by
        rw [responder.store.Server.data_below_loop]
        simp only [hlt, ↓reduceIte, hrec, bind_ok]
        rfl
      obtain ⟨i1, hi1, hnext⟩ := next_ok
        (responder.store.Server.data_below_loop MI s x a cls none true) i (records_room hi)
      obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc oc x _ a y.name n _ _
        hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
      obtain ⟨sn, hsn, hsnv⟩ := DnsEngineNames.zones_same_name_rfc oc x _ a y.name n _ _
        hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
      by_cases hc : ((recordRows MI s)[i.val]'hil).class = cls
      · simp only [hc, decide_true, Bool.true_and, ↓reduceIte, hoc, hbb, bind_ok] at hf
        cases bb
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', ⟨-, hab, -⟩⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbbv.mpr hab) (by simp)
        · simp only [↓reduceIte, hsn, bind_ok] at hf
          by_cases hk : (((recordRows MI s)[i.val]'hil).kind = responder.store.NS ∨
              ((recordRows MI s)[i.val]'hil).kind = responder.store.DS) ∧ sn = true
          · have hskip : ((decide (((recordRows MI s)[i.val]'hil).kind = responder.store.NS) ||
                decide (((recordRows MI s)[i.val]'hil).kind = responder.store.DS)) && sn) = true := by
              simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hk
            simp only [hskip, ↓reduceIte] at hf
            right
            refine ⟨?_, i1, hi1, hf.trans hnext⟩
            rintro ⟨h, y', hy', ⟨-, -, hno⟩⟩
            rw [hy.rr, Option.some.injEq] at hy'; subst hy'
            exact hno ⟨hk.1, hsnv.mp hk.2⟩
          · have : ((decide (((recordRows MI s)[i.val]'hil).kind = responder.store.NS) ||
                decide (((recordRows MI s)[i.val]'hil).kind = responder.store.DS)) && sn) = false := by
              apply Bool.eq_false_iff.mpr
              intro hskip
              apply hk
              simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hskip
            simp only [this, Bool.false_eq_true, ↓reduceIte] at hf
            left
            refine ⟨⟨hil, y, hy.rr, ⟨hc, hbbv.mp rfl, fun ⟨hk1, he⟩ => hk ⟨hk1, hsnv.mpr he⟩⟩⟩, hf⟩
      · simp only [hc, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hf
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, ⟨hc', -⟩⟩
        exact hc hc')
    (by
      intro i hi
      rw [responder.store.Server.data_below_loop]
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp [this])
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨b, hb, fun hbf j hj y hy hc hab => ?_⟩
  by_contra hno
  have := hiff.mpr ⟨j, by simp, lt_records MI hg hj, ⟨hj, y, hy, ⟨hc, hab, hno⟩⟩⟩
  rw [hbf] at this; cases this

/-- A successful `zone_place_ok` permits only exact-origin NS and DS rows of the class. -/
theorem zone_place_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (origin : Slice U8) (cls : U16) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf origin.val = n.flat)
    (h : responder.store.Server.zone_place_ok MI s origin cls = ok (.Ok ())) :
    ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
      ((recordRows MI s)[j]'hj).class = cls → Dns.Name.AtOrBelow y.name n →
      (((recordRows MI s)[j]'hj).kind = responder.store.NS ∨
          ((recordRows MI s)[j]'hj).kind = responder.store.DS) ∧ Dns.Name.Equiv y.name n := by
  have hy0 : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  obtain ⟨b, hb, hbv⟩ := data_below_spec MI hlaw hg origin 0#usize cls n [] hv hy0
  unfold responder.store.Server.zone_place_ok at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  have hfin : ∀ (t : Result (core.result.Result Unit responder.Refusal)),
      (do let b ← responder.store.Server.data_below MI s origin 0#usize cls none true
          if b then ok (core.result.Result.Err responder.Refusal.Outside)
          else ok (core.result.Result.Ok ())) = ok (core.result.Result.Ok ()) →
      b = false := by
    intro _ ht
    rw [hb, bind_ok] at ht
    cases b
    · rfl
    · simp at ht
  cases o with
  | none => exact hbv (hfin (ok (.Ok ())) h)
  | some p =>
    simp only at h
    obtain ⟨o1, -, h⟩ := bind_eq_ok h
    obtain ⟨zr, -, h⟩ := bind_eq_ok h
    obtain ⟨c, -, h⟩ := bind_eq_ok h
    split at h
    · simp at h
    obtain ⟨o2, -, h⟩ := bind_eq_ok h
    obtain ⟨d, -, h⟩ := bind_eq_ok h
    split at h
    · exact hbv (hfin (ok (.Ok ())) h)
    · simp at h

/-- What `zone_rows` leaves when it writes the zone row and the SOA row, with
the SOA RDATA at `dat`. -/
structure ZoneRowsOut (s s1 : responder.Server M Z R B O S X) (z : Usize) (origin : Slice U8)
    (cls : U16) (soa_ttl : U32) (soa : Slice U8) (dat : Usize) : Prop where
  zones_len : s1.zones_len = s.zones_len
  records_len : s1.records_len = s.records_len
  blocked_len : s1.blocked_len = s.blocked_len
  config : s1.config = s.config
  blocked : s1.arenas.blocked = s.arenas.blocked
  sections : s1.arenas.sections = s.arenas.sections
  dat_val : dat.val = s.octets_len.val + origin.length
  octets_len : s1.octets_len.val = s.octets_len.val + origin.length + soa.length
  octets : Frame (octetsOf MI s) (octetsOf MI s1) s.octets_len.val
  octets_length : (octetsOf MI s1).length = (octetsOf MI s).length
  octets_room : s1.octets_len.val ≤ (octetsOf MI s1).length
  origin_at : Dns.slice (octetsOf MI s1) s.octets_len.val origin.length = wireOf origin.val
  soa_at : Dns.slice (octetsOf MI s1) dat.val soa.length = wireOf soa.val
  decode : ∃ rd tbl, Dns.decodeRData (octetsOf MI s1) false []
      (Dns.rdataFormat responder.store.SOA.val cls.val) dat.val (dat.val + soa.length) = .ok (rd, tbl) ∧
    Dns.slice (octetsOf MI s1) dat.val soa.length = Dns.flatRData rd ∧ soa.length < 2 ^ 16
  stage : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st' ∧
      st'.length = st.length
  zones : listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s1.arenas.zones =
    (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).set z.val
      { responder.ZoneRow.EMPTY with
        origin := s.octets_len, origin_len := Slice.len origin, «class» := cls,
        soa := s.records_len }
  records : listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s1.arenas.records =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).set s.records_len.val
      { responder.RecordRow.EMPTY with
        zone := z, owner := s.octets_len, owner_len := Slice.len origin,
        kind := responder.store.SOA, «class» := cls, ttl := soa_ttl, data := dat,
        data_len := Slice.len soa }

/-- `zone_rows`: refused, nothing read changed once the mark goes back;
accepted, `ZoneRowsOut`. -/
theorem zone_rows_spec (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s1 : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (z : Usize) (origin : Slice U8) (cls : U16) (soa_ttl : U32)
    (soa : Slice U8) (res : core.result.Result Unit responder.Refusal)
    (hz : z.val < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (hr : s.records_len.val < (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (on : Dns.Name) (hv : on.Valid) (hx : wireOf origin.val = on.flat)
    (h : responder.store.Server.zone_rows MI s z origin cls soa_ttl soa = ok (res, s1)) :
    (∀ e, res = .Err e → Kept MI s { s1 with octets_len := s.octets_len }) ∧
    (res = .Ok () → ∃ dat, ZoneRowsOut MI s s1 z origin cls soa_ttl soa dat) := by
  have hmark := hg.sizes.octets
  unfold responder.store.Server.zone_rows at h
  obtain ⟨⟨r1, sA⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun _ _ => ?_, fun he => by cases he⟩
    obtain ⟨t1, n1, rfl, _hr5⟩ := append_spec MI hlaw.octets s _ origin _ ha1
    obtain ⟨hl1, -, rfl, ho1⟩ := _hr5
    exact {
      records := rfl,
      zones := rfl,
      blocked := rfl,
      sections := rfl,
      records_len := rfl,
      zones_len := rfl,
      blocked_len := rfl,
      octets_len := rfl,
      config := rfl,
      octets := ⟨hmark, by rw [show octetsOf MI _ = octetsOf MI s from ho1]; exact hmark,
        by rw [show octetsOf MI _ = octetsOf MI s from ho1]⟩,
      octets_length := (by rw [show octetsOf MI _ = octetsOf MI s from ho1]),
      stage := (fun st hst => ⟨st, hst, rfl⟩) }
  | Ok at1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  obtain ⟨⟨r2, sB⟩, ha2, h⟩ := bind_eq_ok h
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
    subst hcf1
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ _ => append_then_err_kept MI hlaw hg origin soa at1 e ha1 ha2, fun he => by cases he⟩
  | Ok at2 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
  subst hcf1
  have _hta := two_appends MI hlaw hg origin soa at1 at2 ha1 ha2
  have hg2 := _hta.good; have hat1 := _hta.at1_eq; have hat2 := _hta.at2_val; have hn2 := _hta.octets_len_val
  have hf12 := _hta.frame; have hsl1 := _hta.slice_x; have hsl2 := _hta.slice_y; have hlim2 := _hta.octets_len_le
  have hzl2 := _hta.zones_len; have hrl2 := _hta.records_len; have hcf2' := _hta.config_eq
  have hza2 := _hta.arena_zones; have hra2 := _hta.arena_records; have hba2 := _hta.arena_blocked; have hbl2 := _hta.blocked_len
  have hsa2 := _hta.arena_stage; have hsec2 := _hta.arena_sections; have hshape2 := _hta.server_eq; have hlen2 := _hta.octets_cap
  obtain ⟨⟨b1, sC⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨⟨t3, sc, hs3, hst⟩, hdec⟩ := encodableSound MI hlaw _ _ _ _ _ _ _ _ _ he
  cases b1 with
  | false =>
    change ok (core.result.Result.Err responder.Refusal.Data, sC) = ok (res, s1) at h
    rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    refine ⟨fun _ _ => ?_, fun he => by cases he⟩
    have ho3' : octetsOf MI { sC with octets_len := s.octets_len } = octetsOf MI sB := by rw [hs3]; rfl
    refine {
      records := ?_,
      zones := ?_,
      blocked := ?_,
      sections := ?_,
      records_len := ?_,
      zones_len := ?_,
      blocked_len := ?_,
      octets_len := rfl,
      config := ?_,
      octets := (by rw [ho3']; exact hf12),
      octets_length := (by rw [ho3']; exact hlen2),
      stage := ?_ }
    · show sC.arenas.records = s.arenas.records; rw [hs3]; exact hra2
    · show sC.arenas.zones = s.arenas.zones; rw [hs3]; exact hza2
    · show sC.arenas.blocked = s.arenas.blocked; rw [hs3]; exact hba2
    · show sC.arenas.sections = s.arenas.sections; rw [hs3]; exact hsec2
    · show sC.records_len = s.records_len; rw [hs3]; exact hrl2
    · show sC.zones_len = s.zones_len; rw [hs3]; exact hzl2
    · show sC.blocked_len = s.blocked_len; rw [hs3]; exact hbl2
    · show sC.config = s.config; rw [hs3]; exact hcf2'
    · intro st0 hst0
      show ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref sC.arenas.stage = ok st' ∧ _
      rw [hs3]; exact hst st0 (by rw [hsa2]; exact hst0)
  | true =>
  obtain ⟨⟨zs, backZ⟩, hmz, h⟩ := bind_eq_ok h
  have hmz' := mut_ok hlaw.zones hmz
  have hzsl : listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst sC.arenas.zones = zs.val :=
    listOf_ok _ _ _ hmz'.1
  have hzC : sC.arenas.zones = s.arenas.zones := by rw [hs3]; exact hza2
  have hrC : sC.arenas.records = s.arenas.records := by rw [hs3]; exact hra2
  have hrlC : sC.records_len = s.records_len := by rw [hs3]; exact hrl2
  have hzlt : z.val < zs.length := by
    have := hz; rw [← hzC, hzsl] at this; simpa [Slice.length] using this
  obtain ⟨zs1, hzs1, hzs1v⟩ := Library.ok_of_spec (Slice.update_spec zs z
    ({ responder.ZoneRow.EMPTY with
       origin := at1, origin_len := Slice.len origin, «class» := cls, soa := sC.records_len } :
      responder.ZoneRow) hzlt)
  obtain ⟨zs1', hzs1', h⟩ := bind_eq_ok h
  rw [hzs1, ok.injEq] at hzs1'
  subst hzs1'
  obtain ⟨⟨rs, backR⟩, hmr, h⟩ := bind_eq_ok h
  have hmr' := mut_ok hlaw.records hmr
  have hrsl : listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst sC.arenas.records = rs.val :=
    listOf_ok _ _ _ hmr'.1
  have hrlt : sC.records_len.val < rs.length := by
    have := hr; rw [← hrC, hrsl, ← hrlC] at this; simpa [Slice.length] using this
  obtain ⟨rs1, hrs1, hrs1v⟩ := Library.ok_of_spec (Slice.update_spec rs sC.records_len
    ({ responder.RecordRow.EMPTY with
       zone := z, owner := at1, owner_len := Slice.len origin, kind := responder.store.SOA,
       «class» := cls, ttl := soa_ttl, data := at2, data_len := Slice.len soa } : responder.RecordRow)
    hrlt)
  obtain ⟨rs1', hrs1', h⟩ := bind_eq_ok h
  rw [hrs1, ok.injEq] at hrs1'
  subst hrs1'
  rw [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1; subst h2
  refine ⟨(fun _ he => by cases he), fun _ => ⟨at2, ?_⟩⟩
  have hzl1 : zs1.length = zs.length := by rw [hzs1v]; simp [Slice.length]
  have hrl1 : rs1.length = rs.length := by rw [hrs1v]; simp [Slice.length]
  have hZ := listOf_ok _ _ _ (hmz'.2 zs1 hzl1)
  have hR := listOf_ok _ _ _ (hmr'.2 rs1 hrl1)
  have hoC : octetsOf MI sC = octetsOf MI sB := by rw [hs3]; rfl
  have hoF : octetsOf MI { sC with arenas := { sC.arenas with zones := backZ zs1, records := backR rs1 } } =
      octetsOf MI sB := hoC
  have hdl : at2.val + soa.length ≤ (octetsOf MI sB).length := by
    have := hlim2; rw [hn2] at this; rw [hat2]; omega
  have hownl : origin.length = on.flat.length := by
    have := congrArg List.length hx; simpa [wireOf] using this
  have hosl : Dns.slice (octetsOf MI sB) at1.val (Slice.len origin).val = on.flat := by
    rw [hat1, ← hx]; simpa using hsl1
  have hob : at1.val + (Slice.len origin).val ≤ (octetsOf MI sB).length := by
    have := hlim2; rw [hn2] at this; rw [hat1]; simp only [Slice.len_val]; omega
  have hom : (octetsOf MI sB).length + 32 ≤ Usize.max := by
    obtain ⟨sec, st, _har⟩ := hg2.sizes.arenas
    have hle := _har.stage_room; have hmax := _har.stage_max
    omega
  obtain ⟨rd, tbl, hdec1, _hr4⟩ := hdec rfl (by simpa using hdl) on hv
    (by simpa using hownl) hosl hob hom
  obtain ⟨hfl1, hrdl⟩ := _hr4
  refine {
    zones_len := ?_,
    records_len := ?_,
    blocked_len := ?_,
    config := ?_,
    blocked := ?_,
    sections := ?_,
    dat_val := hat2,
    octets_len := ?_,
    octets := ?_,
    octets_length := ?_,
    octets_room := ?_,
    origin_at := ?_,
    soa_at := ?_,
    decode := ?_,
    stage := ?_,
    zones := ?_,
    records := ?_ }
  · show sC.zones_len = s.zones_len; rw [hs3]; exact hzl2
  · show sC.records_len = s.records_len; exact hrlC
  · show sC.blocked_len = s.blocked_len; rw [hs3]; exact hbl2
  · show sC.config = s.config; rw [hs3]; exact hcf2'
  · show sC.arenas.blocked = s.arenas.blocked; rw [hs3]; exact hba2
  · show sC.arenas.sections = s.arenas.sections; rw [hs3]; exact hsec2
  · show sC.octets_len.val = _; rw [hs3]; exact hn2
  · rw [hoF]; exact hf12
  · rw [hoF]; exact hlen2
  · rw [hoF]; show sC.octets_len.val ≤ _; rw [hs3]; exact hlim2
  · rw [hoF]; simpa [Slice.length] using hsl1
  · rw [hoF]; simpa [Slice.length] using hsl2
  · rw [hoF]; exact ⟨rd, tbl, by simpa using hdec1, ⟨by simpa using hfl1, by simpa using hrdl⟩⟩
  · intro st0 hst0
    show ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref sC.arenas.stage = ok st' ∧ _
    rw [hs3]; exact hst st0 (by rw [hsa2]; exact hst0)
  · show listOf _ (backZ zs1) = _
    rw [hZ, hzs1v, Slice.set_val_eq, ← hzsl, hzC, hat1, hrlC]
  · show listOf _ (backR rs1) = _
    rw [hR, hrs1v, Slice.set_val_eq, ← hrsl, hrC, hat1, hrlC]

/-- The rules but the apex NS RRs of a zone holding its SOA RR only. -/
theorem rulesSans_soa (on : Dns.Name) (cls : Fin (2 ^ 16)) (x : Dns.RR) (hv : Dns.Name.Valid on)
    (hxn : x.name = on) (hxt : x.type.val = Dns.RRType.soa) (hxc : x.rclass = cls) :
    RulesSans ⟨on, cutsOf on [x]⟩ cls [x] := by
  have hx6 : x.type.val = 6 := hxt
  have hcuts : cutsOf on [x] = [] := by
    have := cutsOf_snoc_of_not_ns on [] x (by rw [hx6]; simp [Dns.RRType.ns])
    rw [List.nil_append] at this; rw [this]; simp [cutsOf]
  rw [hcuts]
  have hmem : ∀ r ∈ [x], r = x := fun r hr => List.mem_singleton.mp hr
  refine {
    structure_sans := {
      origin_valid := hv
      soa := ⟨x, List.mem_singleton_self _, by rw [hxn]; exact eqv_refl _, ⟨hxc, hxt, ?_⟩⟩
      cuts_ok := ?_
      cuts_disjoint := List.Pairwise.nil
      ns_under_cut := ?_
      nxt_unique := ?_
      ds_at_cut := ?_
    }
    cname_exclusive := ?_
    dname_rules := ?_
    ttls_uniform := ⟨?_, ?_⟩
    in_zone := ?_
  }
  · intro r hr _ _ _
    obtain rfl := hmem r hr
    exact ⟨⟨eqv_refl _, rfl, rfl, ⟨rfl, fun _ => rfl⟩⟩, rfl⟩
  · intro c hc; cases hc
  · intro r hr _ hk
    obtain rfl := hmem r hr
    rw [hx6] at hk; simp [Dns.RRType.ns] at hk
  · intro a ha hat
    obtain rfl := hmem a ha
    rw [hx6] at hat; simp at hat
  · intro r hr _ hk
    obtain rfl := hmem r hr
    rw [hx6] at hk; simp at hk
  · intro a ha hat
    obtain rfl := hmem a ha
    rw [hx6] at hat; simp [Dns.RRType.cname] at hat
  · intro d hd hdt
    obtain rfl := hmem d hd
    rw [hx6] at hdt; simp at hdt
  · intro a ha hat
    obtain rfl := hmem a ha
    rw [hx6] at hat; simp at hat
  · intro a ha b hb _
    obtain rfl := hmem a ha
    obtain rfl := hmem b hb
    rfl
  · intro r hr
    obtain rfl := hmem r hr
    exact ⟨hxc, by rw [hxn]; exact below_refl _⟩

theorem rowOk_append_zones {o : Dns.Bytes} {lim : Nat} {zs more : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) : RowOk o lim (zs ++ more) r x := by
  refine {
    rr := h.rr,
    owner := h.owner,
    data := h.data,
    flat := h.flat,
    zone := ?_,
    ttl := h.ttl,
    kind := h.kind,
    rdlen := h.rdlen }
  have hz := h.zone
  cases hq : zs[r.zone.val]? with
  | none => rw [hq] at hz; cases hz
  | some q =>
    have hlt := (List.getElem?_eq_some_iff.mp hq).1
    rw [List.getElem?_append_left hlt]; exact hz

theorem zone_lt {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) : r.zone.val < zs.length := by
  have hz := h.zone
  cases hq : zs[r.zone.val]? with
  | none => rw [hq] at hz; cases hz
  | some q => exact (List.getElem?_eq_some_iff.mp hq).1

/-- The store just after `zone_rows` wrote zone `z = zones_len` and its SOA
row, with both counts moved on: every rule holds but zone `z`'s apex NS RRs. -/
theorem new_zone_good {config : responder.Config}
    {s s1 : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    (origin : Slice U8) (cls : U16) (soa_ttl : U32) (soa : Slice U8) (on : Dns.Name)
    (hv : Dns.Name.Valid on) (hx : wireOf origin.val = on.flat)
    (hcls : 1 ≤ cls.val ∧ cls.val < 254) (httl : soa_ttl.val < 2 ^ 31)
    (hblk0 : ∀ br ∈ blockedRows MI s, ∀ m,
      NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow on m)
    (hpl : ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
      ((recordRows MI s)[j]'hj).class = cls → Dns.Name.AtOrBelow y.name on →
      (((recordRows MI s)[j]'hj).kind = responder.store.NS ∨
          ((recordRows MI s)[j]'hj).kind = responder.store.DS) ∧ Dns.Name.Equiv y.name on)
    (hzroom : s.zones_len.val < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (hrroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (dat : Usize) (hout : ZoneRowsOut MI s s1 s.zones_len origin cls soa_ttl soa dat)
    (i4 i5 : Usize) (hi4 : i4.val = s.zones_len.val + 1) (hi5 : i5.val = s.records_len.val + 1) :
    StoreGoodW MI (some s.zones_len.val) config { s1 with zones_len := i4, records_len := i5 } := by
  set s1' : responder.Server M Z R B O S X := { s1 with zones_len := i4, records_len := i5 } with hs1'
  set zrow : responder.ZoneRow :=
    { responder.ZoneRow.EMPTY with
      origin := s.octets_len, origin_len := Slice.len origin, «class» := cls, soa := s.records_len }
    with hzrow
  set srow : responder.RecordRow :=
    { responder.RecordRow.EMPTY with
      zone := s.zones_len, owner := s.octets_len, owner_len := Slice.len origin,
      kind := responder.store.SOA, «class» := cls, ttl := soa_ttl, data := dat,
      data_len := Slice.len soa } with hsrow
  have hmark := hg.sizes.octets
  have hzl0 := zoneRows_length MI (hg.toW MI none)
  have hrl0 := recordRows_length MI (hg.toW MI none)
  -- the rows in use
  have hzr' : DnsResponderRun.zoneRows MI s1' = DnsResponderRun.zoneRows MI s ++ [zrow] := by
    show (listOf _ s1.arenas.zones).take i4.val = _
    rw [hout.zones, hi4, take_set_succ _ _ _ hzroom]; rfl
  have hrr' : recordRows MI s1' = recordRows MI s ++ [srow] := by
    show (listOf _ s1.arenas.records).take i5.val = _
    rw [hout.records, hi5, take_set_succ _ _ _ hrroom]; rfl
  have hbr' : blockedRows MI s1' = blockedRows MI s := by
    show (listOf _ s1.arenas.blocked).take s1.blocked_len.val = _
    rw [hout.blocked, hout.blocked_len]; rfl
  have ho' : octetsOf MI s1' = octetsOf MI s1 := rfl
  have hol' : s1'.octets_len = s1.octets_len := rfl
  have hf : Frame (octetsOf MI s) (octetsOf MI s1') s.octets_len.val := hout.octets
  have hlim : s.octets_len.val ≤ s1'.octets_len.val := by
    rw [hol', hout.octets_len]; omega
  have hrrOld : ∀ r ∈ recordRows MI s, rrOf (octetsOf MI s1') r = rrOf (octetsOf MI s) r := by
    intro r hr; obtain ⟨x, hx⟩ := hg.rows r hr; exact rrOf_frame hx hf
  have hol : origin.length = on.flat.length := by
    have := congrArg List.length hx; simpa [wireOf] using this
  have hon : NameAt (octetsOf MI s1') s1'.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    refine ⟨hv, by simpa using hol, ?_, ?_⟩
    · rw [hol', hout.octets_len]; simp
    · rw [← hx, ho']; simpa using hout.origin_at
  obtain ⟨rd, tbl, hdec, _hr3⟩ := hout.decode; obtain ⟨hfl, hrdl⟩ := _hr3
  set x : Dns.RR := {
    «name» := on,
    type := fin16 responder.store.SOA,
    rclass := fin16 cls,
    ttlRaw := fin32 soa_ttl,
    rdata := rd } with hxdef
  have hrow : RowOk (octetsOf MI s1') s1'.octets_len.val (DnsResponderRun.zoneRows MI s1') srow x := by
    obtain ⟨-, hon2, hon3, hon4⟩ := hon
    refine new_rowOk srow on rd tbl hv hon4 hon2 hon3
      (by rw [ho']; simp only [hsrow]; simpa using hdec)
      (by rw [ho']; simp only [hsrow]; simpa using hfl) ?_ ?_ httl ?_
      (by simp only [hsrow]; simpa using hrdl)
    · simp only [hsrow]
      rw [hol', hout.octets_len, hout.dat_val]; simp
    · simp only [hsrow, hzr']
      rw [List.getElem?_append_right (by rw [hzl0])]
      simp [hzl0, hzrow]
    · simp only [hsrow]
      rw [SOA_val]
      exact {
        ne_zero := by omega, ne_opt := by omega, ne_tkey := by omega, ne_tsig := by omega,
        not_qtype := by omega }
  -- each zone's RRs
  have hrowz : ∀ r ∈ recordRows MI s, r.zone.val < s.zones_len.val := by
    intro r hr; obtain ⟨y, hy⟩ := hg.rows r hr; have := zone_lt hy; rw [hzl0] at this; exact this
  have hzrrOld : ∀ p, p ≠ s.zones_len.val → zoneRRs MI s1' p = zoneRRs MI s p := by
    intro p hp
    simp only [zoneRRs]
    rw [hrr', List.filter_append]
    have : [srow].filter (fun r => decide (r.zone.val = p)) = [] := by simp [hsrow, Ne.symm hp]
    rw [this, List.append_nil]
    apply List.filterMap_congr
    intro r hr
    exact hrrOld r (List.mem_of_mem_filter hr)
  have hzrrNew : zoneRRs MI s1' s.zones_len.val = [x] := by
    simp only [zoneRRs]
    rw [hrr', List.filter_append]
    have h1 : (recordRows MI s).filter (fun r => decide (r.zone.val = s.zones_len.val)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr; have := hrowz r hr; simp; omega
    rw [h1, List.nil_append]
    simp only [hsrow] at hrow ⊢
    simp [hrow.rr]
  have hzoOld : ∀ p zr, zr ∈ DnsResponderRun.zoneRows MI s → p ≠ s.zones_len.val → zoneOf MI s1' p zr = zoneOf MI s p zr := by
    intro p zr hm hp
    obtain ⟨i, hi, hrow⟩ := List.getElem_of_mem hm
    obtain ⟨n, hn⟩ := ((hg.toW MI none).zoneRowsOk i hi).origin
    rw [hrow] at hn
    have h1 := nameAt_of hn
    have h2 := nameAt_of (nameAt_frame hn hf (le_refl _))
    simp only [zoneOf, hzrrOld p hp, h1, h2]
  have hzoNew : zoneOf MI s1' s.zones_len.val zrow = (⟨on, cutsOf on [x]⟩, fin16 cls, [x]) := by
    simp only [zoneOf, hzrrNew, hzrow]
    rw [nameAt_of hon]; rfl
  have hheld : (dataOf MI s1').held = (dataOf MI s).held ++ [x] := by
    simp only [dataOf]
    rw [hrr', List.filterMap_append]
    congr 1
    · exact List.filterMap_congr hrrOld
    · simp [hrow.rr]
  have hzget : ∀ p (hp : p < (DnsResponderRun.zoneRows MI s).length),
      (DnsResponderRun.zoneRows MI s1')[p]'(by rw [hzr']; simp; omega) =
        (DnsResponderRun.zoneRows MI s)[p] := by
    intro p hp; simp only [hzr']; rw [List.getElem_append_left hp]
  have hcls' : fin16 cls = x.rclass := rfl
  obtain ⟨sec, st, har⟩ := hg.sizes.arenas
  have h1 := hg.sizes.sameConfig; have h2 := hg.sizes.payload; have h5 := hg.sizes.blocked
  have hrowsOk := hg.rows; have hzrows := hg.zoneRowsOk; have hzones := hg.zones
  have httls := hg.ttls; have horig := hg.origins; have hblks := hg.blocked
  obtain ⟨st', hst', hstl⟩ := hout.stage st har.stage_ref
  have hsecs : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s1'.arenas.sections = ok sec := by
    rw [show s1'.arenas.sections = s.arenas.sections from hout.sections]; exact har.sections_ref
  refine {
    sizes := {
      sameConfig := ?_, payload := h2, zones := ?_, records := ?_, blocked := ?_, octets := ?_,
      arenas := ⟨sec, st', {
        sections_ref := hsecs, stage_ref := hst',
        sections_ge := har.sections_ge, sections_le := har.sections_le,
        stage_room := ?_, stage_max := by rw [hstl]; exact har.stage_max }⟩ },
    rows := ?_, zoneRowsOk := ?_, zones := ?_, ttls := ?_, origins := ?_, blocked := ?_, apex := ?_ }
  · show s1.config = config; rw [hout.config]; exact h1
  · show i4.val ≤ (listOf _ s1.arenas.zones).length
    rw [hout.zones, List.length_set, hi4]; omega
  · show i5.val ≤ (listOf _ s1.arenas.records).length
    rw [hout.records, List.length_set, hi5]; omega
  · show s1.blocked_len.val ≤ (listOf _ s1.arenas.blocked).length
    rw [hout.blocked, hout.blocked_len]; exact h5
  · exact hout.octets_room
  · rw [ho', hout.octets_length, hstl]; exact har.stage_room
  -- rows
  · intro r hr
    rw [hrr', List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · obtain ⟨y, hy⟩ := hrowsOk r hr
      rw [hzr']
      exact ⟨y, rowOk_append_zones (rowOk_frame hy hf hlim)⟩
    · exact ⟨x, hrow⟩
  -- zone rows
  · intro p hp
    have hp' : p < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hp; simpa using hp
    by_cases hpz : p < (DnsResponderRun.zoneRows MI s).length
    · rw [hzget p hpz]
      have hzz := hzrows p hpz
      obtain ⟨n, hn⟩ := hzz.origin
      obtain ⟨r, hsr⟩ := hzz.soa
      have hr := hsr.row_eq
      refine {
        origin := ⟨n, nameAt_frame hn hf hlim⟩, cls := hzz.cls,
        soa := ⟨r, {
          row_eq := ?_, zone_eq := hsr.zone_eq, kind_soa := hsr.kind_soa,
          owner_eq := hsr.owner_eq, owner_len_eq := hsr.owner_len_eq }⟩ }
      rw [hrr']
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hr
      rw [List.getElem?_append_left hlt]; exact hr
    · have hpe : p = (DnsResponderRun.zoneRows MI s).length := by omega
      subst hpe
      have : (DnsResponderRun.zoneRows MI s1')[(DnsResponderRun.zoneRows MI s).length]'hp = zrow := by
        simp only [hzr']; simp
      rw [this]
      refine {
        origin := ⟨on, hon⟩, cls := hcls,
        soa := ⟨srow, {
          row_eq := ?_, zone_eq := ?_, kind_soa := ?_, owner_eq := rfl, owner_len_eq := rfl }⟩ }
      · rw [hrr']; simp [hrl0, hzrow]
      · show s.zones_len.val = (DnsResponderRun.zoneRows MI s).length; rw [hzl0]
      · show responder.store.SOA.val = Dns.RRType.soa; rw [SOA_val]; rfl
  -- zones
  · intro zd hzd
    simp only [dataOf, List.mem_map] at hzd
    obtain ⟨⟨zr, p⟩, hpm, rfl⟩ := hzd
    obtain ⟨hpl', hpe⟩ := List.mem_zipIdx' hpm
    have hp' : p < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hpl'; simpa using hpl'
    by_cases hpz : p < (DnsResponderRun.zoneRows MI s).length
    · have e : zr = (DnsResponderRun.zoneRows MI s)[p] := by rw [hpe]; exact hzget p hpz
      subst e
      show RulesSans (zoneOf MI s1' p _).1 (zoneOf MI s1' p _).2.1 (zoneOf MI s1' p _).2.2
      rw [hzoOld p _ (List.getElem_mem hpz) (by rw [hzl0] at hpz; omega)]
      exact ((zoneRules_iff _ _ _).mp (hzones _ (zoneOf_mem MI s p hpz))).2
    · have hpe' : p = (DnsResponderRun.zoneRows MI s).length := by omega
      subst hpe'
      have e : zr = zrow := by
        rw [hpe]; simp only [hzr']; simp
      subst e
      show RulesSans (zoneOf MI s1' _ zrow).1 (zoneOf MI s1' _ zrow).2.1 (zoneOf MI s1' _ zrow).2.2
      rw [hzl0, hzoNew]
      exact rulesSans_soa on _ x hv rfl (by show (fin16 responder.store.SOA).val = _; rw [fin16_val, SOA_val]; rfl) rfl
  -- one TTL per RRSet
  · rw [hheld]
    have hno : ∀ a ∈ (dataOf MI s).held, ¬ Dns.SameRRSet a x := by
      intro a ha hab
      obtain ⟨j, hj, y, _hr2⟩ := (held_iff MI s (fun y => y = a)).mp ⟨a, ha, rfl⟩
      obtain ⟨hy, rfl⟩ := _hr2
      obtain ⟨he, hc, ht, _hr1⟩ := hab; obtain ⟨-, -⟩ := _hr1
      obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy
      have hjc : ((recordRows MI s)[j]'hj).class = cls := fin16_inj (by rw [← hyc]; exact hc)
      obtain ⟨hk, -⟩ := hpl j hj y hy hjc (below_of_eqv he)
      have : fin16 ((recordRows MI s)[j]'hj).kind = fin16 responder.store.SOA := by rw [← hyt]; exact ht
      rcases hk with hk | hk
      · rw [hk] at this
        have := congrArg Fin.val this
        rw [fin16_val, fin16_val, NS_val, SOA_val] at this
        cases this
      · rw [hk] at this
        have := congrArg Fin.val this
        rw [fin16_val, fin16_val, DS_val, SOA_val] at this
        cases this
    intro a ha b hb hab
    simp only [List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact httls a ha b hb hab
    · exact absurd hab (hno a ha)
    · exact absurd (sameRRSet_symm hab) (hno b hb)
    · rfl
  -- origins
  · intro i j hi hj hij hc
    have hsoaOrig : ∀ p (hp : p < (DnsResponderRun.zoneRows MI s).length),
        ((DnsResponderRun.zoneRows MI s)[p]).class = cls →
        ¬ Dns.Name.Equiv (zoneOf MI s p (DnsResponderRun.zoneRows MI s)[p]).1.origin on := by
      intro p hp hpc he
      have hzz := hzrows p hp
      obtain ⟨n, hn⟩ := hzz.origin
      obtain ⟨r, hsr⟩ := hzz.soa
      have hr := hsr.row_eq; have hrz := hsr.zone_eq; have hrk := hsr.kind_soa
      have hro := hsr.owner_eq; have hrol := hsr.owner_len_eq
      obtain ⟨hlt, hre⟩ := List.getElem?_eq_some_iff.mp hr
      obtain ⟨y, hy⟩ := hrowsOk r (by rw [← hre]; exact List.getElem_mem hlt)
      have hyn : y.name = n := by
        have := hy.owner; rw [hro, hrol] at this; exact nameAt_unique this hn
      have hzo : (zoneOf MI s p (DnsResponderRun.zoneRows MI s)[p]).1.origin = n := by
        simp only [zoneOf, nameAt_of hn]; rfl
      rw [hzo] at he
      have hrc : r.class = cls := by
        have := hy.zone
        rw [hrz, List.getElem?_eq_getElem hp, Option.map_some, Option.some.injEq] at this
        rw [← this, hpc]
      have hy' : rrOf (octetsOf MI s)
          ((recordRows MI s)[((DnsResponderRun.zoneRows MI s)[p]).soa.val]'hlt) = some y := by
        rw [hre]; exact hy.rr
      have hjc : ((recordRows MI s)[((DnsResponderRun.zoneRows MI s)[p]).soa.val]'hlt).class = cls := by
        rw [hre]; exact hrc
      obtain ⟨hk, -⟩ := hpl _ hlt y hy' hjc (below_of_eqv (by rw [hyn]; exact he))
      rw [hre] at hk
      rcases hk with hns | hds
      · have hkind := congrArg UScalar.val hns
        rw [NS_val] at hkind
        rw [hkind] at hrk
        simp [Dns.RRType.soa] at hrk
      · have hkind := congrArg UScalar.val hds
        rw [DS_val] at hkind
        rw [hkind] at hrk
        simp [Dns.RRType.soa] at hrk
    have hi' : i < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hi; simpa using hi
    have hj' : j < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hj; simpa using hj
    have hlast : (DnsResponderRun.zoneRows MI s1')[(DnsResponderRun.zoneRows MI s).length]'(by
        rw [hzr']; simp) = zrow := by simp only [hzr']; simp
    have hzoNew' : (zoneOf MI s1' (DnsResponderRun.zoneRows MI s).length zrow).1.origin = on := by
      rw [hzl0, hzoNew]
    by_cases hiz : i < (DnsResponderRun.zoneRows MI s).length <;>
      by_cases hjz : j < (DnsResponderRun.zoneRows MI s).length
    · rw [hzget i hiz, hzget j hjz] at hc ⊢
      rw [hzoOld i _ (List.getElem_mem hiz) (by rw [hzl0] at hiz; omega),
        hzoOld j _ (List.getElem_mem hjz) (by rw [hzl0] at hjz; omega)]
      exact horig i j hiz hjz hij hc
    · have hje : j = (DnsResponderRun.zoneRows MI s).length := by omega
      subst hje
      rw [hzget i hiz, hlast] at hc ⊢
      rw [hzoOld i _ (List.getElem_mem hiz) (by rw [hzl0] at hiz; omega), hzoNew']
      exact hsoaOrig i hiz hc
    · have hie : i = (DnsResponderRun.zoneRows MI s).length := by omega
      subst hie
      rw [hzget j hjz, hlast] at hc ⊢
      rw [hzoOld j _ (List.getElem_mem hjz) (by rw [hzl0] at hjz; omega), hzoNew']
      exact fun he => hsoaOrig j hjz hc.symm (eqv_symm he)
    · exact absurd (by omega : i = j) hij
  -- blocked names
  · intro b hb
    rw [hbr'] at hb
    obtain ⟨m, hm, hno⟩ := hblks b hb
    refine ⟨m, nameAt_frame hm hf hlim, ?_⟩
    rw [hheld]
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hno y hy
    · exact hblk0 b hb m hm
  -- the apex NS RRs of every other zone
  · intro p hp hw
    have hp' : p < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hp; simpa using hp
    have hpz : p < (DnsResponderRun.zoneRows MI s).length := by
      by_contra hc
      exact hw (by rw [show p = s.zones_len.val by omega])
    rw [hzget p hpz, hzoOld p _ (List.getElem_mem hpz) (by rw [hzl0] at hpz; omega)]
    exact ((zoneRules_iff _ _ _).mp (hzones _ (zoneOf_mem MI s p hpz))).1

open Classical in
/-- How many indices below `a` meet `P`. -/
noncomputable def matchCount (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | a + 1 => matchCount P a + if P a then 1 else 0

theorem matchCount_succ_pos (P : Nat → Prop) (a : Nat) (h : P a) :
    matchCount P (a + 1) = matchCount P a + 1 := by
  simp [matchCount, h]

theorem matchCount_succ_neg (P : Nat → Prop) (a : Nat) (h : ¬ P a) :
    matchCount P (a + 1) = matchCount P a := by
  simp [matchCount, h]

theorem matchCount_mono (P : Nat → Prop) (a b : Nat) (h : a ≤ b) : matchCount P a ≤ matchCount P b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact le_refl _
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · have h1 := ih (by omega)
      have h2 : matchCount P b ≤ matchCount P (b + 1) := by
        by_cases hp : P b
        · have := matchCount_succ_pos P b hp; omega
        · have := matchCount_succ_neg P b hp; omega
      omega
    · subst h'
      exact le_refl _

theorem matchCount_congr (P Q : Nat → Prop) (a : Nat) (h : ∀ j, j < a → (P j ↔ Q j)) :
    matchCount P a = matchCount Q a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have e := ih (fun j hj => h j (by omega))
    by_cases hp : P a
    · rw [matchCount_succ_pos P a hp, matchCount_succ_pos Q a ((h a (by omega)).mp hp), e]
    · rw [matchCount_succ_neg P a hp, matchCount_succ_neg Q a (fun hq => hp ((h a (by omega)).mpr hq)), e]


end AddZone

end DnsResponderStore

import DnsEngine.Lemmas.Responder.Store.Shared
import DnsEngine.Lemmas.Responder.Store.SameData

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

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

namespace DnsResponderStore

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## `add_record` -/

section AddRecord

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What the store needs of `Server::encodable`: it writes only the stage, in
place, and the scratch; and what it accepts is RDATA the spec decodes, its
octets as the encoder writes them, when the owner is a valid name in line.
`encodableSound` proves it. -/
def EncodableSound : Prop :=
  ∀ (s s' : responder.Server M Z R B O S X) (owner owner_len : Usize) (kind cls : U16)
    (data data_len : Usize) (b : Bool),
    responder.store.Server.encodable MI s owner owner_len kind cls data data_len = ok (b, s') →
    (∃ t sc, s' = { s with arenas := { s.arenas with stage := t, sections := s.arenas.sections }, scratch := sc } ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length) ∧
    (b = true → data.val + data_len.val ≤ (octetsOf MI s).length →
      ∀ n : Dns.Name, n.Valid → owner_len.val = n.flat.length →
      Dns.slice (octetsOf MI s) owner.val owner_len.val = n.flat →
      owner.val + owner_len.val ≤ (octetsOf MI s).length →
      (octetsOf MI s).length + 32 ≤ Usize.max →
      ∃ rd tbl, Dns.decodeRData (octetsOf MI s) false [] (Dns.rdataFormat kind.val cls.val) data.val
          (data.val + data_len.val) = .ok (rd, tbl) ∧
        Dns.slice (octetsOf MI s) data.val data_len.val = Dns.flatRData rd ∧ data_len.val < 2 ^ 16)

/-- `Server::encodable` meets `EncodableSound` (`DnsResponderEncodable.encodable_spec`). -/
theorem encodableSound (hlaw : DnsResponderArena.MemoryLawful MI) : EncodableSound MI :=
  fun s s' owner owner_len kind cls data data_len b h =>
    have hs := DnsResponderEncodable.encodable_spec MI hlaw s s' owner owner_len kind cls data data_len b h
    ⟨hs.1, fun hb _ => hs.2 hb⟩

/-- What a refused call leaves as it was: every arena but the octets past
the mark and the stage's contents, every count, and the configuration. -/
structure Kept (s s' : responder.Server M Z R B O S X) : Prop where
  records : s'.arenas.records = s.arenas.records
  zones : s'.arenas.zones = s.arenas.zones
  blocked : s'.arenas.blocked = s.arenas.blocked
  sections : s'.arenas.sections = s.arenas.sections
  records_len : s'.records_len = s.records_len
  zones_len : s'.zones_len = s.zones_len
  blocked_len : s'.blocked_len = s.blocked_len
  octets_len : s'.octets_len = s.octets_len
  config : s'.config = s.config
  octets : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val
  octets_length : (octetsOf MI s').length = (octetsOf MI s).length
  stage : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st' ∧
      st'.length = st.length

theorem Kept.refl {s : responder.Server M Z R B O S X} (h : s.octets_len.val ≤ (octetsOf MI s).length) :
    Kept MI s s :=
  {
    records := rfl,
    zones := rfl,
    blocked := rfl,
    sections := rfl,
    records_len := rfl,
    zones_len := rfl,
    blocked_len := rfl,
    octets_len := rfl,
    config := rfl,
    octets := ⟨h, h, rfl⟩,
    octets_length := rfl,
    stage := (fun st hst => ⟨st, hst, rfl⟩) }

/-- What every `add_record` keeps: the zone rows, and the octets below the
mark, which does not go back. -/
structure Grows (s s' : responder.Server M Z R B O S X) : Prop where
  zones : s'.arenas.zones = s.arenas.zones
  zones_len : s'.zones_len = s.zones_len
  octets : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val
  mark : s.octets_len.val ≤ s'.octets_len.val

theorem Kept.grows {s s' : responder.Server M Z R B O S X} (h : Kept MI s s') : Grows MI s s' :=
  ⟨h.zones, h.zones_len, h.octets, by rw [h.octets_len]⟩

theorem frame_trans {o o1 o2 : Dns.Bytes} {m m1 : Nat} (h1 : Frame o o1 m) (h2 : Frame o1 o2 m1)
    (hm : m ≤ m1) : Frame o o2 m := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  refine ⟨a1, by omega, ?_⟩
  rw [c1, show o1.take m = (o1.take m1).take m by rw [List.take_take, Nat.min_eq_left hm], c2,
    List.take_take, Nat.min_eq_left hm]

/-- After the two appends of `add_record`: the invariant, the octets kept below
the old mark, and the owner and RDATA in place. -/
structure TwoAppends (w : Option Nat) (config : responder.Config)
    (s s2 : responder.Server M Z R B O S X) (x y : Slice U8) (at1 at2 : Usize) : Prop where
  good : StoreGoodW MI w config s2
  at1_eq : at1 = s.octets_len
  at2_val : at2.val = s.octets_len.val + x.length
  octets_len_val : s2.octets_len.val = s.octets_len.val + x.length + y.length
  frame : Frame (octetsOf MI s) (octetsOf MI s2) s.octets_len.val
  slice_x : Dns.slice (octetsOf MI s2) s.octets_len.val x.length = wireOf x.val
  slice_y : Dns.slice (octetsOf MI s2) at2.val y.length = wireOf y.val
  octets_len_le : s2.octets_len.val ≤ (octetsOf MI s2).length
  zones_len : s2.zones_len = s.zones_len
  records_len : s2.records_len = s.records_len
  config_eq : s2.config = s.config
  arena_zones : s2.arenas.zones = s.arenas.zones
  arena_records : s2.arenas.records = s.arenas.records
  arena_blocked : s2.arenas.blocked = s.arenas.blocked
  blocked_len : s2.blocked_len = s.blocked_len
  arena_stage : s2.arenas.stage = s.arenas.stage
  arena_sections : s2.arenas.sections = s.arenas.sections
  zone_rrs : ∀ z, zoneRRs MI s2 z = zoneRRs MI s z
  data_eq : dataOf MI s2 = dataOf MI s
  zone_rows : DnsResponderRun.zoneRows MI s2 = DnsResponderRun.zoneRows MI s
  record_rows : recordRows MI s2 = recordRows MI s
  blocked_rows : blockedRows MI s2 = blockedRows MI s
  zone_of : ∀ z zr, zr ∈ DnsResponderRun.zoneRows MI s → zoneOf MI s2 z zr = zoneOf MI s z zr
  server_eq : s2 = { s with octets_len := s2.octets_len, arenas := { s.arenas with octets := s2.arenas.octets } }
  octets_cap : (octetsOf MI s2).length = (octetsOf MI s).length

theorem two_appends (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s1 s2 : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x y : Slice U8)
    (at1 at2 : Usize)
    (h1 : responder.store.Server.append MI s x = ok (.Ok at1, s1))
    (h2 : responder.store.Server.append MI s1 y = ok (.Ok at2, s2)) :
    TwoAppends MI w config s s2 x y at1 at2 := by
  have hmark := hg.sizes.octets
  obtain ⟨t1, n1, rfl, _hr9⟩ := append_spec MI hlaw.octets s _ x _ h1
  obtain ⟨hl1, rfl, hn1, ho1⟩ := _hr9
  have hroom1 : s.octets_len.val + x.length ≤ (octetsOf MI s).length := by
    have := hl1; rw [ho1] at this
    simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
    simp only [Slice.length]; omega
  have ho1' : octetsOf MI { s with octets_len := n1, arenas := { s.arenas with octets := t1 } } =
      (octetsOf MI s).take s.octets_len.val ++ wireOf x.val ++
        (octetsOf MI s).drop (s.octets_len.val + (wireOf x.val).length) := by
    rw [ho1]; simp [wireOf, Slice.length]
  obtain ⟨hf1, hlen1, hsl1⟩ := frame_of_append ho1' (by simp [wireOf]; exact hroom1)
  have hg1 := good_of_octets MI hg t1 n1 hf1 (by omega) hl1 (by omega)
  set s1 := ({ s with octets_len := n1, arenas := { s.arenas with octets := t1 } } :
    responder.Server M Z R B O S X) with hs1
  obtain ⟨t2, n2, rfl, _hr8⟩ := append_spec MI hlaw.octets s1 _ y _ h2
  obtain ⟨hl2, hat2, hn2, ho2⟩ := _hr8
  have hm1 : s1.octets_len.val ≤ (octetsOf MI s1).length := by
    rw [hl1]; have e : s1.octets_len = n1 := by rw [hs1]
    rw [e]; omega
  have hroom2 : s1.octets_len.val + y.length ≤ (octetsOf MI s1).length := by
    have := hl2; rw [ho2] at this
    simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
    simp only [Slice.length]; omega
  have ho2' : octetsOf MI { s1 with octets_len := n2, arenas := { s1.arenas with octets := t2 } } =
      (octetsOf MI s1).take s1.octets_len.val ++ wireOf y.val ++
        (octetsOf MI s1).drop (s1.octets_len.val + (wireOf y.val).length) := by
    rw [ho2]; simp [wireOf, Slice.length]
  obtain ⟨hf2, hlen2, hsl2⟩ := frame_of_append ho2' (by simp [wireOf]; exact hroom2)
  have hn1v : s1.octets_len.val = s.octets_len.val + x.length := hn1
  have hg2 := good_of_octets MI hg1 t2 n2 hf2 (by omega) hl2 (by rw [hl1]; omega)
  have hf12 := frame_trans hf1 hf2 (by omega)
  obtain ⟨-, hzr1, hzo1, hd1⟩ := dataOf_frame MI (s := s) (s' := s1) hg rfl rfl hf1
  obtain ⟨-, hzr2, hzo2, hd2⟩ := dataOf_frame MI (s := s1)
    (s' := { s1 with octets_len := n2, arenas := { s1.arenas with octets := t2 } }) hg1 rfl rfl hf2
  have hat2v : at2.val = s.octets_len.val + x.length := by rw [hat2]; exact hn1v
  refine {
    good := hg2, at1_eq := rfl, at2_val := hat2v, octets_len_val := by rw [hn2, hn1v],
    frame := hf12, slice_x := ?_, slice_y := ?_, octets_len_le := by rw [hl2, hl1, hn2, hn1v]; omega,
    zones_len := rfl, records_len := rfl, config_eq := rfl,
    arena_zones := rfl, arena_records := rfl, arena_blocked := rfl, blocked_len := rfl,
    arena_stage := rfl, arena_sections := rfl,
    zone_rrs := fun z => (hzr2 z).trans (hzr1 z), data_eq := hd2.trans hd1,
    zone_rows := rfl, record_rows := rfl, blocked_rows := rfl,
    zone_of := fun z zr => ?_, server_eq := rfl, octets_cap := by rw [hl2, hl1] }
  · rw [← slice_frame hf2 (by omega)]
    simp only [wireOf, List.length_map] at hsl1
    exact hsl1
  · simp only [wireOf, List.length_map] at hsl2
    rw [hat2]
    exact hsl2
  · intro hm
    rw [hzo2 z zr hm, hzo1 z zr hm]

/-- The first append of `add_record` done and the second refused: the mark
goes back, the invariant holds. -/
theorem append_then_err (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s1 s2 : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x y : Slice U8)
    (at1 : Usize) (why : responder.Refusal)
    (h1 : responder.store.Server.append MI s x = ok (.Ok at1, s1))
    (h2 : responder.store.Server.append MI s1 y = ok (.Err why, s2)) :
    StoreGoodW MI w config { s2 with octets_len := s.octets_len } := by
  have hmark := hg.sizes.octets
  obtain ⟨t1, n1, hs1, _hr7⟩ := append_spec MI hlaw.octets s _ x _ h1; obtain ⟨hl1, -, hn1, ho1⟩ := _hr7
  obtain ⟨t2, n2, hs2, _hr6⟩ := append_spec MI hlaw.octets s1 _ y _ h2; obtain ⟨hl2, -, -, ho2⟩ := _hr6
  have hroom1 : s.octets_len.val + x.length ≤ (octetsOf MI s).length := by
    have := hl1; rw [ho1] at this
    simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
    simp only [Slice.length]; omega
  have ho1' : octetsOf MI s1 = (octetsOf MI s).take s.octets_len.val ++ wireOf x.val ++
      (octetsOf MI s).drop (s.octets_len.val + (wireOf x.val).length) := by
    rw [ho1]; simp [wireOf, Slice.length]
  obtain ⟨hf1, -, -⟩ := frame_of_append ho1' (by simp [wireOf]; exact hroom1)
  have he : ({ s2 with octets_len := s.octets_len } : responder.Server M Z R B O S X) =
      { s with octets_len := s.octets_len, arenas := { s.arenas with octets := t2 } } := by
    rw [hs2, hs1]
  rw [he]
  have ho : octetsOf MI { s with octets_len := s.octets_len, arenas := { s.arenas with octets := t2 } } =
      octetsOf MI s2 := by rw [hs2]; rfl
  refine good_of_octets MI hg t2 s.octets_len ?_ (le_refl _) ?_ hmark
  · rw [ho, ho2]; exact hf1
  · rw [ho, hl2, hl1]

/-- The first append of `add_record` done and the second refused: nothing
read changed. -/
theorem append_then_err_kept (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s1 s2 : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (x y : Slice U8) (at1 : Usize) (why : responder.Refusal)
    (h1 : responder.store.Server.append MI s x = ok (.Ok at1, s1))
    (h2 : responder.store.Server.append MI s1 y = ok (.Err why, s2)) :
    Kept MI s { s2 with octets_len := s.octets_len } := by
  have hmark := hg.sizes.octets
  obtain ⟨t1, n1, hs1, _hr5⟩ := append_spec MI hlaw.octets s _ x _ h1; obtain ⟨hl1, -, hn1, ho1⟩ := _hr5
  obtain ⟨t2, n2, hs2, _hr4⟩ := append_spec MI hlaw.octets s1 _ y _ h2; obtain ⟨hl2, -, -, ho2⟩ := _hr4
  have hroom1 : s.octets_len.val + x.length ≤ (octetsOf MI s).length := by
    have := hl1; rw [ho1] at this
    simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
    simp only [Slice.length]; omega
  have ho1' : octetsOf MI s1 = (octetsOf MI s).take s.octets_len.val ++ wireOf x.val ++
      (octetsOf MI s).drop (s.octets_len.val + (wireOf x.val).length) := by
    rw [ho1]; simp [wireOf, Slice.length]
  obtain ⟨hf1, -, -⟩ := frame_of_append ho1' (by simp [wireOf]; exact hroom1)
  have ho : octetsOf MI { s2 with octets_len := s.octets_len } = octetsOf MI s1 := by
    rw [← ho2]; rfl
  have hframe : Frame (octetsOf MI s) (octetsOf MI { s2 with octets_len := s.octets_len })
      s.octets_len.val := by rw [ho]; exact hf1
  have hlen : (octetsOf MI { s2 with octets_len := s.octets_len }).length = (octetsOf MI s).length := by
    rw [ho, hl1]
  subst hs2; subst hs1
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
    octets := hframe,
    octets_length := hlen,
    stage := (fun st hst => ⟨st, hst, rfl⟩) }

/-- The new row's RR facts on a state whose octets hold the owner and RDATA
in place. -/
theorem new_rowOk {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    (row : responder.RecordRow) (n : Dns.Name) (rd : Dns.RData) (tbl : Dns.Table)
    (hv : Dns.Name.Valid n) (hown : Dns.slice o row.owner.val row.owner_len.val = n.flat)
    (hol : row.owner_len.val = n.flat.length) (holim : row.owner.val + row.owner_len.val ≤ lim)
    (hdec : Dns.decodeRData o false [] (Dns.rdataFormat row.kind.val row.class.val) row.data.val
      (row.data.val + row.data_len.val) = .ok (rd, tbl))
    (hfl : Dns.slice o row.data.val row.data_len.val = Dns.flatRData rd)
    (hdlim : row.data.val + row.data_len.val ≤ lim)
    (hz : (zs[row.zone.val]?).map responder.ZoneRow.class = some row.class)
    (httl : row.ttl.val < 2 ^ 31) (hk : ZoneType row.kind.val) (hrl : row.data_len.val < 2 ^ 16) :
    RowOk o lim zs row {
      «name» := n,
      type := fin16 row.kind,
      rclass := fin16 row.class,
      ttlRaw := fin32 row.ttl,
      rdata := rd } := by
  have hna : NameAt o lim row.owner.val row.owner_len.val n := ⟨hv, hol, holim, hown⟩
  refine {
    rr := ?_,
    owner := hna,
    data := hdlim,
    flat := hfl,
    zone := hz,
    ttl := httl,
    kind := hk,
    rdlen := hrl }
  unfold rrOf
  rw [nameAt_of hna, hdec]

/-- `held` saying yes: zone `zone` has a row of TYPE `kind` owned by the name. -/
theorem held_true (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (owner : Slice U8) (kind : U16) (data : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (hx : wireOf owner.val = n.flat) :
    ∀ k (i : Usize), s.records_len.val - i.val ≤ k →
      responder.store.Server.held_loop MI s zone owner kind data i = ok true →
      ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
        ((recordRows MI s)[j]'hj).zone = zone ∧ ((recordRows MI s)[j]'hj).kind = kind ∧
        Dns.Name.Equiv y.name n := by
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  intro k
  induction k with
  | zero =>
    intro i hk h
    rw [responder.store.Server.held_loop] at h
    have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
    simp [this] at h
  | succ k ih =>
    intro i hk h
    rw [responder.store.Server.held_loop] at h
    by_cases hlt : i < s.records_len
    swap
    · simp [hlt] at h
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, b, _hr3⟩ := owned_by_spec MI hlaw hg i hi owner 0#usize n [] hv hy0
    obtain ⟨hrec, hy, hown, hbv⟩ := _hr3
    obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.held_loop MI s zone owner kind data) i
      (records_room hi)
    simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨oc, hoc, -⟩ := octets_ok MI hlaw s
      rw [hoc, bind_ok, hown, bind_ok] at h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      by_cases hb : (b && b1) = true
      · simp only [Bool.and_eq_true] at hb
        exact ⟨i.val, hil, y, ⟨hy.rr, hc.1, hc.2, hbv.mp hb.1⟩⟩
      · rw [ite_f hb] at h
        exact ih i1 (by omega) (by rw [← hnext]; exact h)
    · exact ih i1 (by omega) (by rw [← hnext]; exact h)

/-- A row's RR's RDATA fits the format of the row's TYPE and CLASS. -/
theorem rowOk_fits {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) (hlim : lim ≤ o.length) :
    Dns.Wire.RData.Fits (Dns.rdataFormat r.kind.val r.class.val) x.rdata := by
  have hrr := h.rr
  unfold rrOf at hrr
  split at hrr
  · rename_i nn dd tt hnn hdd
    simp only [Option.some.injEq] at hrr
    rw [← hrr]
    have hdl := h.data
    exact DnsEncFlat.decodeRData_fits _ false _ hdd (by omega) (by omega)
  · cases hrr

/-- `held` saying no: no row of zone `zone` from `i` on holds a copy of the
RR `x` (owner `n`, the TYPE `kind`, RDATA `data`) as RFC 2181 5 compares RRs. -/
theorem held_false (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (owner : Slice U8) (kind : U16) (data : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (hx : wireOf owner.val = n.flat) (x : Dns.RR) (hxn : Dns.Name.Equiv x.name n)
    (hxt : x.type = fin16 kind) (cls : U16)
    (hxf : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) x.rdata)
    (hxd : wireOf data.val = Dns.flatRData x.rdata)
    (hcls : ∀ (hz : zone.val < (DnsResponderRun.zoneRows MI s).length),
      ((DnsResponderRun.zoneRows MI s)[zone.val]'hz).class = cls) :
    ∀ k (i : Usize), s.records_len.val - i.val ≤ k →
      responder.store.Server.held_loop MI s zone owner kind data i = ok false →
      ∀ j (hj : j < (recordRows MI s).length), i.val ≤ j → ∀ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = zone → ¬ Dns.SameRR y x := by
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  intro k
  induction k with
  | zero =>
    intro i hk h j hj hij
    have := recordRows_length MI hg
    omega
  | succ k ih =>
    intro i hk h j hj hij y hy hjz hs
    rw [responder.store.Server.held_loop] at h
    by_cases hlt : i < s.records_len
    swap
    · have := recordRows_length MI hg
      have : ¬ i.val < s.records_len.val := by simpa using hlt
      omega
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.held_loop MI s zone owner kind data) i
      (records_room hi)
    rcases Nat.lt_or_eq_of_le hij with hij' | hije
    · -- a later row: the loop goes on past row `i` (or says yes, which it did not)
      obtain ⟨hil, y', b, _hr2⟩ := owned_by_spec MI hlaw hg i hi owner 0#usize n [] hv hy0
      obtain ⟨hrec, hy', hown, hbv⟩ := _hr2
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
      split at h
      · obtain ⟨oc, hoc, -⟩ := octets_ok MI hlaw s
        rw [hoc, bind_ok, hown, bind_ok] at h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        by_cases hb : (b && b1) = true
        · rw [ite_t hb] at h; simp at h
        · rw [ite_f hb] at h
          exact ih i1 (by omega) (by rw [← hnext]; exact h) j hj (by omega) y hy hjz hs
      · exact ih i1 (by omega) (by rw [← hnext]; exact h) j hj (by omega) y hy hjz hs
    · -- row `i` itself: `same_data` said no, but the RDATA compare the same
      subst hije
      obtain ⟨hil, y', b, _hr1⟩ := owned_by_spec MI hlaw hg i hi owner 0#usize n [] hv hy0
      obtain ⟨hrec, hy', hown, hbv⟩ := _hr1
      have hyy : y' = y := Option.some.inj (hy'.rr.symm.trans hy)
      subst y'
      obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy
      have hk : ((recordRows MI s)[i.val]'hj).kind = kind :=
        fin16_inj (by rw [← hyt, ← hxt]; exact hs.1.2.2.1)
      have hb : b = true := hbv.mpr (eqv_trans hs.1.1 hxn)
      simp only [hlt, ↓reduceIte, hrec, bind_ok, hjz, hk, and_self, decide_true, Bool.and_self] at h
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      rw [hoc, bind_ok, hown, bind_ok] at h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      cases b1
      swap
      · simp [hb] at h
      -- the row's class is the zone's
      have hzl : zone.val < (DnsResponderRun.zoneRows MI s).length := by
        have hz := hy'.zone
        rw [hjz] at hz
        by_contra hn
        rw [List.getElem?_eq_none (by omega)] at hz
        simp at hz
      have hrc : ((recordRows MI s)[i.val]'hj).class = cls := by
        have hz := hy'.zone
        rw [hjz, List.getElem?_eq_getElem hzl, Option.map_some, Option.some.injEq] at hz
        rw [← hz, hcls hzl]
      have hfy := rowOk_fits hy' hg.sizes.octets
      rw [hrc] at hfy
      have hdl := hy'.data
      have hom := hg.sizes.octets
      have hmx : ((recordRows MI s)[i.val]'hj).data.val + ((recordRows MI s)[i.val]'hj).data_len.val ≤
          Usize.max := by
        have h1 := oc.property; rw [hov] at hom; simp only [wireOf, List.length_map] at hom; omega
      refine DnsResponderLookupSets.same_data_false kind cls.val oc
        data ((recordRows MI s)[i.val]'hj).data ((recordRows MI s)[i.val]'hj).data_len 0#usize
        (Slice.len data) y.rdata x.rdata (by rw [← hk]; exact hfy) hxf ?_ ?_ ?_ ?_ hmx ?_ hs.2 hb1
      · rw [← hov]; exact at_of_slice (by rw [hy'.flat])
      · have := congrArg List.length hy'.flat
        simp only [Dns.slice, List.length_take, List.length_drop] at this
        omega
      · exact ⟨[], by simp [hxd]⟩
      · have := congrArg List.length hxd
        simp only [wireOf, List.length_map] at this
        simp only [Slice.len_val, Slice.length]; exact this
      · scalar_tac

/-- What `add_record` leaves besides the invariant: accepted, the zone holds
an RR of the record's TYPE owned by its owner; refused, nothing read changed
(`Kept`). -/
structure AddOut (s s' : responder.Server M Z R B O S X) (zone : Usize) (rec : responder.store.Data)
    (res : core.result.Result Unit responder.Refusal) : Prop where
  added : res = .Ok () → ∃ n, Dns.Name.Valid n ∧ wireOf rec.owner.val = n.flat ∧
    ∃ y ∈ zoneRRs MI s' zone.val, y.type = fin16 rec.kind ∧ Dns.Name.Equiv y.name n
  kept : ∀ e, res = .Err e → Kept MI s s'
  grows : Grows MI s s'

theorem residual_err {T : Type} (e : responder.Refusal) (r1 : core.result.Result T responder.Refusal)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame responder.Refusal) (.Err e) = ok r1) : r1 = .Err e := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  exact h.symm

/-- A refused call keeps the policy. -/
theorem Cuts.of_kept {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) (hk : Kept MI s s') (hc : Cuts MI s) :
    Cuts MI s' :=
  Cuts.of_view MI (SameView.of_frame MI hg
    (by simp only [DnsResponderRun.zoneRows, hk.zones, hk.zones_len])
    (by simp only [recordRows, hk.records, hk.records_len]) hk.octets) hc

/-- A state with the zone rows and origins of `s`: the view reads the same
origins and CLASSes. -/
theorem orgOf_push {s s' : responder.Server M Z R B O S X}
    (hz : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
    (ho : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s → (zoneOf MI s' k zr).1.origin = (zoneOf MI s k zr).1.origin) :
    orgOf MI s' = orgOf MI s ∧ clOf MI s' = clOf MI s := by
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · unfold orgOf
    rw [hz]
    rcases h : (DnsResponderRun.zoneRows MI s)[k]? with _ | zr
    · rfl
    · exact ho k zr (List.mem_of_getElem? h)
  · unfold clOf
    rw [hz]

/-- Rows added to zones of `s` that keep `Share`: the policy holds after. -/
theorem cuts_push {s s' : responder.Server M Z R B O S X} (hc : Cuts MI s)
    (hz : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
    (ho : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s → (zoneOf MI s' k zr).1.origin = (zoneOf MI s k zr).1.origin)
    (hshare : DnsResponderStoreShare.Share (DnsResponderRun.zoneRows MI s).length (orgOf MI s) (clOf MI s)
      (zoneRRs MI s'))
    (hgrow : ∀ k, ∀ r ∈ zoneRRs MI s k, r ∈ zoneRRs MI s' k)
    (hnd : ∀ z, z < (DnsResponderRun.zoneRows MI s).length → (zoneRRs MI s' z).Pairwise (fun a b => ¬ Dns.SameRR a b)) :
    Cuts MI s' := by
  obtain ⟨horg, hcl⟩ := orgOf_push MI hz ho
  refine ⟨?_, ?_, by rw [hz]; exact hnd⟩
  · rw [hz, horg, hcl]; exact hshare
  · rw [hz, horg, hcl]
    refine DnsResponderStoreShare.NestedV.grow hc.nested (fun k hk c hcm => ?_)
    rw [cutsAt_of MI s hk] at hcm
    have hk' : k < (DnsResponderRun.zoneRows MI s').length := by rw [hz]; exact hk
    rw [cutsAt_of MI s' hk', horg]
    exact cutsOf_grow _ _ _ (hgrow k) c hcm


end AddRecord

end DnsResponderStore

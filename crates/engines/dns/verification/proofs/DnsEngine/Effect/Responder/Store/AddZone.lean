import DnsEngine.Effect.Responder.Store.DataClass
import DnsEngine.Effect.Responder.Store.Scan
import DnsEngine.Effect.Responder.Store.Try
import DnsEngine.Effect.Names.NameBytes

/-! # `Server::add_zone`, the one place proofs read it

`add_zone` adds a zone with its origin, CLASS, SOA record and first name
server (`AddZone.ns`). In order: a CLASS that is not one of data or a TTL
of 2^31 and up (`Data`); a blocked origin (`Blocked`); the place checks
(`zone_place_ok`) pass on their refusal; the arenas must have
room for the zone and its 3 rows plus the cuts it shares (`cut_rows`,
`NoRoom`). Then the zone and SOA rows are written (`zone_rows`; on a
refusal `octets_len` is set back), the zone and SOA row counted, the cuts'
NS rows copied in (`mirror_cut`), the rows of the zone around it below the origin
moved in (`move_below`) and the NS record added (`add_record`; on a refusal the counts
and `octets_len` are set back and the rows moved back). At last the zone's rows at cuts are marked (`mark_cuts`). `add_zone_effect`
states it as `AddZone.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Names

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The NS record at the origin of `zone`. -/
abbrev AddZone.ns (zone : responder.store.Zone) : records.Record :=
  { owner := zone.origin, ttl_s := zone.name_server_ttl_s, data := .Ns zone.name_server }

/-- A zone may have the CLASS and its SOA record the TTL (RFC 2181 8). -/
abbrev AddZone.Good (cls : U16) (ttl : U32) : Prop := DataClass cls.val ∧ ttl.val < 2 ^ 31

/-- The CLASS and TTL may be held, the origin is not blocked, and
`zone_place_ok` accepts it inside `outer`. -/
inductive AddZone.Placed (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16)
    (soa_ttl : U32) (outer : Option Usize) : Prop
  | mk
      (good : AddZone.Good «class» soa_ttl)
      (notBlocked : responder.store.Server.is_blocked MI s origin 0#usize = ok false)
      (place : responder.store.Server.zone_place_ok MI s origin «class» =
        ok (core.result.Result.Ok outer))

/-- The rows the zone needs (`n`: 3 and the cuts it shares) against the
arenas' room: `fits` false when they fit. -/
inductive AddZone.Room (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16)
    (outer : Option Usize) : Bool → Prop
  | mk {c n m : Usize} {zs : Slice responder.ZoneRow} {rs : Slice responder.RecordRow} {full : Bool}
      (cut : responder.store.Server.cut_rows MI s origin «class» outer = ok c) (rows : 3#usize + c = ok n)
      (zones : MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst.as_ref s.arenas.zones = ok zs)
      (need : s.records_len + n = ok m)
      (records : MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records = ok rs)
      (verdict : ((s.zones_len >= Slice.len zs) || (m > Slice.len rs)) = full) :
      AddZone.Room s origin «class» outer full

/-- The rows strictly below `origin` of zone `outer`, if any, moved to zone `z`. -/
def AddZone.Took (origin : Slice U8) (z : Usize) :
    Option Usize → responder.Server M Z R B O S X → responder.Server M Z R B O S X → Prop
  | none, s, s' => s = s'
  | some p, s, s' => responder.store.Server.move_below MI s p z origin = ok s'

/-- The rows zone `z` took given back to zone `outer`, if any. -/
def AddZone.GaveBack (origin : Slice U8) (z : Usize) :
    Option Usize → responder.Server M Z R B O S X → responder.Server M Z R B O S X → Prop
  | none, s, s' => s = s'
  | some p, s, s' => responder.store.Server.move_below MI s z p origin = ok s'

/-- The zone and SOA rows written (`zone_rows`), counted, the cuts' NS rows
copied in (`mirror_cut`) and `outer`'s rows moved in, leaving `s3`. -/
inductive AddZone.Made (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16)
    (soa_ttl : U32) (soa : records.Soa) (outer : Option Usize) : responder.Server M Z R B O S X → Prop
  | mk {u : Unit} {s1 s2 s3 : responder.Server M Z R B O S X} {z1 n1 : Usize}
      (rows : responder.store.Server.zone_rows MI s s.zones_len origin «class» soa_ttl soa =
        ok (core.result.Result.Ok u, s1))
      (zones : s.zones_len + 1#usize = ok z1) (records : s.records_len + 1#usize = ok n1)
      (mirror : responder.store.Server.mirror_cut MI { s1 with zones_len := z1, records_len := n1 }
        s.zones_len origin «class» outer = ok s2)
      (took : AddZone.Took MI origin s.zones_len outer s2 s3) :
      AddZone.Made s origin «class» soa_ttl soa outer s3

/-- What `add_zone` answers and the server it leaves, the origin's octets
being `origin`. -/
inductive AddZone.Run (s : responder.Server M Z R B O S X) (zone : responder.store.Zone)
    (origin : Slice U8) :
    core.result.Result Usize responder.Refusal → responder.Server M Z R B O S X → Prop
  | data (bad : ¬ AddZone.Good zone.class zone.soa_ttl_s) :
      AddZone.Run s zone origin (core.result.Result.Err responder.Refusal.Data) s
  | blocked (good : AddZone.Good zone.class zone.soa_ttl_s)
      (blocked : responder.store.Server.is_blocked MI s origin 0#usize = ok true) :
      AddZone.Run s zone origin (core.result.Result.Err responder.Refusal.Blocked) s
  | misplaced {e : responder.Refusal} (good : AddZone.Good zone.class zone.soa_ttl_s)
      (notBlocked : responder.store.Server.is_blocked MI s origin 0#usize = ok false)
      (place : responder.store.Server.zone_place_ok MI s origin zone.class =
        ok (core.result.Result.Err e)) :
      AddZone.Run s zone origin (core.result.Result.Err e) s
  | noRoom {outer : Option Usize} (placed : AddZone.Placed MI s origin zone.class zone.soa_ttl_s outer)
      (room : AddZone.Room MI s origin zone.class outer true) :
      AddZone.Run s zone origin (core.result.Result.Err responder.Refusal.NoRoom) s
  | rowsFail {outer : Option Usize} {e : responder.Refusal} {s1 : responder.Server M Z R B O S X}
      (placed : AddZone.Placed MI s origin zone.class zone.soa_ttl_s outer)
      (room : AddZone.Room MI s origin zone.class outer false)
      (rows : responder.store.Server.zone_rows MI s s.zones_len origin zone.class zone.soa_ttl_s zone.soa =
        ok (core.result.Result.Err e, s1)) :
      AddZone.Run s zone origin (core.result.Result.Err e)
        { s1 with octets_len := s.octets_len }
  | nsFails {outer : Option Usize} {e : responder.Refusal} {s2 s3 s4 : responder.Server M Z R B O S X}
      (placed : AddZone.Placed MI s origin zone.class zone.soa_ttl_s outer)
      (room : AddZone.Room MI s origin zone.class outer false)
      (made : AddZone.Made MI s origin zone.class zone.soa_ttl_s zone.soa outer s2)
      (add : responder.store.Server.add_record MI s2 s.zones_len (AddZone.ns zone) =
        ok (core.result.Result.Err e, s3))
      (back : AddZone.GaveBack MI origin s.zones_len outer
        { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len } s4) :
      AddZone.Run s zone origin (core.result.Result.Err e) s4
  | added {outer : Option Usize} {u : Unit} {s2 s3 s' : responder.Server M Z R B O S X}
      (placed : AddZone.Placed MI s origin zone.class zone.soa_ttl_s outer)
      (room : AddZone.Room MI s origin zone.class outer false)
      (made : AddZone.Made MI s origin zone.class zone.soa_ttl_s zone.soa outer s2)
      (add : responder.store.Server.add_record MI s2 s.zones_len (AddZone.ns zone) =
        ok (core.result.Result.Ok u, s3))
      (mark : responder.store.Server.mark_cuts MI s3 s.zones_len = ok s') :
      AddZone.Run s zone origin (core.result.Result.Ok s.zones_len) s'

/-- The effect of `Server::add_zone`. -/
theorem add_zone_effect (s : responder.Server M Z R B O S X) (zone : responder.store.Zone)
    (r : core.result.Result Usize responder.Refusal) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.add_zone MI s zone = ok (r, s') ↔
      AddZone.Run MI s zone (nameBytes zone.origin) r s' := by
  unfold responder.store.Server.add_zone
  have test : (decide (¬ decide (DataClass zone.class.val) = true) || decide (zone.soa_ttl_s >= 2147483648#u32)) = true ↔
      ¬ AddZone.Good zone.class zone.soa_ttl_s := by
    simp only [AddZone.Good, Bool.or_eq_true, decide_eq_true_eq, not_and_or, not_lt]
    exact or_congr_right (UScalar.le_equiv ..)
  simp only [name_bytes_eq, bind_ok, data_class_eq, test, ite_not]
  constructor
  · intro h
    by_cases hd : AddZone.Good zone.class zone.soa_ttl_s
    case neg =>
      rw [ite_no hd] at h
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddZone.Run.data hd
    rw [ite_yes hd] at h
    obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
    cases b2
    case true =>
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddZone.Run.blocked hd hb2
    obtain ⟨r0, hr0, h⟩ := bind_ok_iff.mp h
    obtain ⟨cf, hcf, h⟩ := bind_ok_iff.mp h
    cases r0
    case Err e =>
      rw [branch_err] at hcf
      have ecf := DnsEffect.Lib.ok_inj hcf
      subst ecf
      obtain ⟨r1, hr1, h⟩ := bind_ok_iff.mp h
      rw [from_residual_err] at hr1
      have er := DnsEffect.Lib.ok_inj hr1
      subst er
      have e' := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e1, e2⟩ := e'
      subst e1 e2
      exact AddZone.Run.misplaced hd hb2 hr0
    rename_i outer
    rw [branch_ok] at hcf
    have ecf := DnsEffect.Lib.ok_inj hcf
    subst ecf
    have placed := AddZone.Placed.mk hd hb2 hr0
    obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
    obtain ⟨n, hn3, h⟩ := bind_ok_iff.mp h
    obtain ⟨zs, hzs, h⟩ := bind_ok_iff.mp h
    obtain ⟨m, hm, h⟩ := bind_ok_iff.mp h
    obtain ⟨rs, hrs, h⟩ := bind_ok_iff.mp h
    by_cases hf : ((s.zones_len >= Slice.len zs) || (m > Slice.len rs)) = true
    · have h' : (if ((s.zones_len >= Slice.len zs) || (m > Slice.len rs)) = true then _ else _) =
          ok (r, s') := h
      rw [ite_yes hf] at h'
      have e := DnsEffect.Lib.ok_inj h'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddZone.Run.noRoom placed (AddZone.Room.mk hc hn3 hzs hm hrs hf)
    have h' : (if ((s.zones_len >= Slice.len zs) || (m > Slice.len rs)) = true then _ else _) =
        ok (r, s') := h
    rw [ite_no hf] at h'
    have hf' : ((s.zones_len >= Slice.len zs) || (m > Slice.len rs)) = false := by
      cases hv : ((s.zones_len >= Slice.len zs) || (m > Slice.len rs))
      · rfl
      · exact absurd hv hf
    have room := AddZone.Room.mk hc hn3 hzs hm hrs hf'
    obtain ⟨p, hp, h'⟩ := bind_ok_iff.mp h'
    obtain ⟨made, s1⟩ := p
    cases made
    case Err e =>
      have e' := DnsEffect.Lib.ok_inj h'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e1, e2⟩ := e'
      subst e1 e2
      exact AddZone.Run.rowsFail placed room hp
    rename_i u
    obtain ⟨z1, hz1, h'⟩ := bind_ok_iff.mp h'
    obtain ⟨n1, hn1, h'⟩ := bind_ok_iff.mp h'
    obtain ⟨s2, hs2, h'⟩ := bind_ok_iff.mp h'
    cases outer with
    | none =>
      have made := AddZone.Made.mk (outer := none) hp hz1 hn1 hs2 rfl
      obtain ⟨⟨r1, s4⟩, hq, h'⟩ := bind_ok_iff.mp h'
      cases r1 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj h')
        exact AddZone.Run.nsFails placed room made hq rfl
      | Ok u =>
        obtain ⟨_, mark, h'⟩ := bind_ok_iff.mp h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj h')
        exact AddZone.Run.added placed room made hq mark
    | some p =>
      obtain ⟨s3, hs3, h'⟩ := bind_ok_iff.mp h'
      have made := AddZone.Made.mk (outer := some p) hp hz1 hn1 hs2 hs3
      obtain ⟨⟨r1, s4⟩, hq, h'⟩ := bind_ok_iff.mp h'
      cases r1 with
      | Err e =>
        obtain ⟨s5, hs5, h'⟩ := bind_ok_iff.mp h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj h')
        exact AddZone.Run.nsFails placed room made hq hs5
      | Ok u =>
        obtain ⟨_, mark, h'⟩ := bind_ok_iff.mp h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj h')
        exact AddZone.Run.added placed room made hq mark
  · intro hr
    cases hr with
    | data hd => simp only [ite_no hd]
    | blocked hd hb2 =>
      simp only [ite_yes hd, hb2, bind_ok, ↓reduceIte]
    | misplaced hd hb2 hr0 =>
      simp only [ite_yes hd, hb2, bind_ok, ↓reduceIte, Bool.false_eq_true, hr0,
        branch_err, from_residual_err]
    | noRoom placed room =>
      cases placed with
      | mk hd hb2 hr0 =>
        cases room with
        | mk hc hn3 hzs hm hrs hf =>
          simp only [ite_yes hd, hb2, bind_ok, ↓reduceIte, Bool.false_eq_true, hr0,
            branch_ok, hc, hn3, hzs, hm, hrs, hf]
    | rowsFail placed room hp =>
      cases placed with
      | mk hd hb2 hr0 =>
        cases room with
        | mk hc hn3 hzs hm hrs hf =>
          simp only [ite_yes hd, hb2, bind_ok, ↓reduceIte, Bool.false_eq_true, hr0,
            branch_ok, hc, hn3, hzs, hm, hrs, hf, hp, uncurry_apply_pair]
    | @nsFails outer _ _ _ _ placed room made hq back =>
      cases placed with
      | mk hd hb2 hr0 =>
        cases room with
        | mk hc hn3 hzs hm hrs hf =>
          cases made with
          | mk hp hz1 hn1 hs2 took =>
            cases outer with
            | none =>
              obtain rfl : _ = _ := took
              obtain rfl : _ = _ := back
              simp only [ite_yes hd, hb2, bind_ok, ↓reduceIte, Bool.false_eq_true,
                hr0, branch_ok, hc, hn3, hzs, hm, hrs, hf, hp, uncurry_apply_pair, hz1, hn1, hs2, hq]
            | some p =>
              have hs3 : responder.store.Server.move_below MI _ _ _ _ = ok _ := took
              have hs5 : responder.store.Server.move_below MI _ _ _ _ = ok _ := back
              simp only [ite_yes hd, hb2, bind_ok, ↓reduceIte, Bool.false_eq_true,
                hr0, branch_ok, hc, hn3, hzs, hm, hrs, hf, hp, uncurry_apply_pair, hz1, hn1, hs2, hq, hs3, hs5]
    | @added outer _ _ _ _ placed room made hq mark =>
      cases placed with
      | mk hd hb2 hr0 =>
        cases room with
        | mk hc hn3 hzs hm hrs hf =>
          cases made with
          | mk hp hz1 hn1 hs2 took =>
            cases outer with
            | none =>
              obtain rfl : _ = _ := took
              simp only [ite_yes hd, hb2, bind_ok, ↓reduceIte, Bool.false_eq_true,
                hr0, branch_ok, hc, hn3, hzs, hm, hrs, hf, hp, uncurry_apply_pair, hz1, hn1, hs2, hq, mark]
            | some p =>
              have hs3 : responder.store.Server.move_below MI _ _ _ _ = ok _ := took
              simp only [ite_yes hd, hb2, bind_ok, ↓reduceIte, Bool.false_eq_true,
                hr0, branch_ok, hc, hn3, hzs, hm, hrs, hf, hp, uncurry_apply_pair, hz1, hn1, hs2, hq, hs3, mark]

end DnsEffect.Responder.Store

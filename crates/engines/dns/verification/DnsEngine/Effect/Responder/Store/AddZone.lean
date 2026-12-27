import DnsEngine.Effect.Responder.Store.Scan
import DnsEngine.Effect.Responder.Store.Try

/-! # `Server::add_zone`, the one place proofs read it

`add_zone` adds a zone with origin `origin` in CLASS `class`, its SOA record
and the NS record `ns` at the origin. In order: an invalid origin is refused
(`Name`); a CLASS of 0 or 254 and up, a TTL of 2^31 and up, or `ns` not an
NS record owned by the origin (`Data`); a blocked origin (`Blocked`); the
place checks (`zone_place_ok`) pass on their refusal; the arenas must have
room for the zone and its 3 rows plus the cuts it shares (`cut_rows`,
`NoRoom`). Then the zone and SOA rows are written (`zone_rows`; on a
refusal `octets_len` is set back), the zone and SOA row counted, the cuts'
NS rows copied in (`mirror_cut`) and `ns` added (`add_record`; on a refusal
the counts and `octets_len` are set back). `add_zone_effect` states it as
`AddZone.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The origin, CLASS, TTL and `ns` pass the checks that read no zone, the
origin is not blocked, and `zone_place_ok` accepts it. -/
inductive AddZone.Placed (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16)
    (soa_ttl : U32) (ns : responder.store.Data) : Prop
  | mk {b1 : Bool} (valid : responder.names.valid origin = ok true)
      (good : (((«class» = 0#u16) || («class» >= 254#u16)) || (soa_ttl >= 2147483648#u32)) ≠ true)
      (nsOwner : zones.same_name ns.owner 0#usize origin 0#usize = ok b1)
      (nsGood : ((ns.kind != responder.store.NS) || (¬ b1)) ≠ true)
      (notBlocked : responder.store.Server.is_blocked MI s origin 0#usize = ok false)
      (place : responder.store.Server.zone_place_ok MI s origin «class» =
        ok (core.result.Result.Ok ()))

/-- The rows the zone needs (`n`: 3 and the cuts it shares) against the
arenas' room: `fits` false when they fit. -/
inductive AddZone.Room (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16) :
    Bool → Prop
  | mk {c n m : Usize} {zs : Slice responder.ZoneRow} {rs : Slice responder.RecordRow} {full : Bool}
      (cut : responder.store.Server.cut_rows MI s origin «class» = ok c) (rows : 3#usize + c = ok n)
      (zones : MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst.as_ref s.arenas.zones = ok zs)
      (need : s.records_len + n = ok m)
      (records : MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records = ok rs)
      (verdict : ((s.zones_len >= Slice.len zs) || (m > Slice.len rs)) = full) :
      AddZone.Room s origin «class» full

/-- The zone and SOA rows written (`zone_rows`), counted, and the cuts' NS
rows copied in (`mirror_cut`), leaving `s2`. -/
inductive AddZone.Made (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16)
    (soa_ttl : U32) (soa : Slice U8) : responder.Server M Z R B O S X → Prop
  | mk {u : Unit} {s1 s2 : responder.Server M Z R B O S X} {z1 n1 : Usize}
      (rows : responder.store.Server.zone_rows MI s s.zones_len origin «class» soa_ttl soa =
        ok (core.result.Result.Ok u, s1))
      (zones : s.zones_len + 1#usize = ok z1) (records : s.records_len + 1#usize = ok n1)
      (mirror : responder.store.Server.mirror_cut MI { s1 with zones_len := z1, records_len := n1 }
        s.zones_len origin «class» = ok s2) :
      AddZone.Made s origin «class» soa_ttl soa s2

/-- What `add_zone` answers and the server it leaves. -/
inductive AddZone.Run (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16)
    (soa_ttl : U32) (soa : Slice U8) (ns : responder.store.Data) :
    core.result.Result Usize responder.Refusal → responder.Server M Z R B O S X → Prop
  | invalid (invalid : responder.names.valid origin = ok false) :
      AddZone.Run s origin «class» soa_ttl soa ns (core.result.Result.Err responder.Refusal.Name) s
  | data (valid : responder.names.valid origin = ok true)
      (bad : (((«class» = 0#u16) || («class» >= 254#u16)) || (soa_ttl >= 2147483648#u32)) = true) :
      AddZone.Run s origin «class» soa_ttl soa ns (core.result.Result.Err responder.Refusal.Data) s
  | nsData {b1 : Bool} (valid : responder.names.valid origin = ok true)
      (good : (((«class» = 0#u16) || («class» >= 254#u16)) || (soa_ttl >= 2147483648#u32)) ≠ true)
      (nsOwner : zones.same_name ns.owner 0#usize origin 0#usize = ok b1)
      (nsBad : ((ns.kind != responder.store.NS) || (¬ b1)) = true) :
      AddZone.Run s origin «class» soa_ttl soa ns (core.result.Result.Err responder.Refusal.Data) s
  | blocked {b1 : Bool} (valid : responder.names.valid origin = ok true)
      (good : (((«class» = 0#u16) || («class» >= 254#u16)) || (soa_ttl >= 2147483648#u32)) ≠ true)
      (nsOwner : zones.same_name ns.owner 0#usize origin 0#usize = ok b1)
      (nsGood : ((ns.kind != responder.store.NS) || (¬ b1)) ≠ true)
      (blocked : responder.store.Server.is_blocked MI s origin 0#usize = ok true) :
      AddZone.Run s origin «class» soa_ttl soa ns (core.result.Result.Err responder.Refusal.Blocked) s
  | misplaced {b1 : Bool} {e : responder.Refusal} (valid : responder.names.valid origin = ok true)
      (good : (((«class» = 0#u16) || («class» >= 254#u16)) || (soa_ttl >= 2147483648#u32)) ≠ true)
      (nsOwner : zones.same_name ns.owner 0#usize origin 0#usize = ok b1)
      (nsGood : ((ns.kind != responder.store.NS) || (¬ b1)) ≠ true)
      (notBlocked : responder.store.Server.is_blocked MI s origin 0#usize = ok false)
      (place : responder.store.Server.zone_place_ok MI s origin «class» =
        ok (core.result.Result.Err e)) :
      AddZone.Run s origin «class» soa_ttl soa ns (core.result.Result.Err e) s
  | noRoom (placed : AddZone.Placed MI s origin «class» soa_ttl ns)
      (room : AddZone.Room MI s origin «class» true) :
      AddZone.Run s origin «class» soa_ttl soa ns (core.result.Result.Err responder.Refusal.NoRoom) s
  | rowsFail {e : responder.Refusal} {s1 : responder.Server M Z R B O S X}
      (placed : AddZone.Placed MI s origin «class» soa_ttl ns)
      (room : AddZone.Room MI s origin «class» false)
      (rows : responder.store.Server.zone_rows MI s s.zones_len origin «class» soa_ttl soa =
        ok (core.result.Result.Err e, s1)) :
      AddZone.Run s origin «class» soa_ttl soa ns (core.result.Result.Err e)
        { s1 with octets_len := s.octets_len }
  | nsFails {e : responder.Refusal} {s2 s3 : responder.Server M Z R B O S X}
      (placed : AddZone.Placed MI s origin «class» soa_ttl ns)
      (room : AddZone.Room MI s origin «class» false)
      (made : AddZone.Made MI s origin «class» soa_ttl soa s2)
      (add : responder.store.Server.add_record MI s2 s.zones_len ns = ok (core.result.Result.Err e, s3)) :
      AddZone.Run s origin «class» soa_ttl soa ns (core.result.Result.Err e)
        { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len }
  | added {u : Unit} {s2 s3 : responder.Server M Z R B O S X}
      (placed : AddZone.Placed MI s origin «class» soa_ttl ns)
      (room : AddZone.Room MI s origin «class» false)
      (made : AddZone.Made MI s origin «class» soa_ttl soa s2)
      (add : responder.store.Server.add_record MI s2 s.zones_len ns = ok (core.result.Result.Ok u, s3)) :
      AddZone.Run s origin «class» soa_ttl soa ns (core.result.Result.Ok s.zones_len) s3

/-- The effect of `Server::add_zone`. -/
theorem add_zone_effect (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16)
    (soa_ttl : U32) (soa : Slice U8) (ns : responder.store.Data)
    (r : core.result.Result Usize responder.Refusal) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.add_zone MI s origin «class» soa_ttl soa ns = ok (r, s') ↔
      AddZone.Run MI s origin «class» soa_ttl soa ns r s' := by
  unfold responder.store.Server.add_zone
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    cases b
    case false =>
      rw [ite_no Bool.false_ne_true] at h
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddZone.Run.invalid hb
    rw [ite_yes rfl] at h
    by_cases hd : (((«class» = 0#u16) || («class» >= 254#u16)) || (soa_ttl >= 2147483648#u32)) = true
    · rw [ite_yes hd] at h
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddZone.Run.data hb hd
    rw [ite_no hd] at h
    obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
    by_cases hn : ((ns.kind != responder.store.NS) || (¬ b1)) = true
    · rw [ite_yes hn] at h
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddZone.Run.nsData hb hd hb1 hn
    rw [ite_no hn] at h
    obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
    cases b2
    case true =>
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact AddZone.Run.blocked hb hd hb1 hn hb2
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
      exact AddZone.Run.misplaced hb hd hb1 hn hb2 hr0
    rename_i u
    cases u
    rw [branch_ok] at hcf
    have ecf := DnsEffect.Lib.ok_inj hcf
    subst ecf
    have placed := AddZone.Placed.mk hb hd hb1 hn hb2 hr0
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
    have made := AddZone.Made.mk hp hz1 hn1 hs2
    obtain ⟨q, hq, h'⟩ := bind_ok_iff.mp h'
    obtain ⟨r1, s3⟩ := q
    cases r1
    case Err e =>
      have e' := DnsEffect.Lib.ok_inj h'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e1, e2⟩ := e'
      subst e1 e2
      exact AddZone.Run.nsFails placed room made hq
    have e' := DnsEffect.Lib.ok_inj h'
    simp only [Prod.mk.injEq] at e'
    obtain ⟨e1, e2⟩ := e'
    subst e1 e2
    exact AddZone.Run.added placed room made hq
  · intro hr
    cases hr with
    | invalid hb => simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | data hb hd => simp only [hb, bind_ok, ↓reduceIte, ite_yes hd]
    | nsData hb hd hb1 hn => simp only [hb, bind_ok, ↓reduceIte, ite_no hd, hb1, ite_yes hn]
    | blocked hb hd hb1 hn hb2 =>
      simp only [hb, bind_ok, ↓reduceIte, ite_no hd, hb1, ite_no hn, hb2]
    | misplaced hb hd hb1 hn hb2 hr0 =>
      simp only [hb, bind_ok, ↓reduceIte, ite_no hd, hb1, ite_no hn, hb2, Bool.false_eq_true, hr0,
        branch_err, from_residual_err]
    | noRoom placed room =>
      cases placed with
      | mk hb hd hb1 hn hb2 hr0 =>
        cases room with
        | mk hc hn3 hzs hm hrs hf =>
          simp only [hb, bind_ok, ↓reduceIte, ite_no hd, hb1, ite_no hn, hb2, Bool.false_eq_true, hr0,
            branch_ok, hc, hn3, hzs, hm, hrs, hf]
    | rowsFail placed room hp =>
      cases placed with
      | mk hb hd hb1 hn hb2 hr0 =>
        cases room with
        | mk hc hn3 hzs hm hrs hf =>
          simp only [hb, bind_ok, ↓reduceIte, ite_no hd, hb1, ite_no hn, hb2, Bool.false_eq_true, hr0,
            branch_ok, hc, hn3, hzs, hm, hrs, hf, hp, uncurry_apply_pair]
    | nsFails placed room made hq =>
      cases placed with
      | mk hb hd hb1 hn hb2 hr0 =>
        cases room with
        | mk hc hn3 hzs hm hrs hf =>
          cases made with
          | mk hp hz1 hn1 hs2 =>
            simp only [hb, bind_ok, ↓reduceIte, ite_no hd, hb1, ite_no hn, hb2, Bool.false_eq_true,
              hr0, branch_ok, hc, hn3, hzs, hm, hrs, hf, hp, uncurry_apply_pair, hz1, hn1, hs2, hq]
    | added placed room made hq =>
      cases placed with
      | mk hb hd hb1 hn hb2 hr0 =>
        cases room with
        | mk hc hn3 hzs hm hrs hf =>
          cases made with
          | mk hp hz1 hn1 hs2 =>
            simp only [hb, bind_ok, ↓reduceIte, ite_no hd, hb1, ite_no hn, hb2, Bool.false_eq_true,
              hr0, branch_ok, hc, hn3, hzs, hm, hrs, hf, hp, uncurry_apply_pair, hz1, hn1, hs2, hq]

end DnsEffect.Responder.Store

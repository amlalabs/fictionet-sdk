import DnsEngine.Lemmas.Responder.Store.Shared

/-! # `Server::is_cut`, against the cuts of the zone

`cut_of_none`: a name `cut_of` finds no cut for is at or below no cut of the
zone. With `cut_owned_iff` that gives `is_cut_rfc`: `is_cut` answers whether
the name is a cut (RFC 2181 6). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The origin of held zone `q`, as the spec reads it, is a name in line in
the octets. -/
theorem origin_at {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (q : Nat)
    (hq : q < (zoneRows MI s).length) :
    NameAt (octetsOf MI s) s.octets_len.val ((zoneRows MI s)[q]'hq).origin.val
      ((zoneRows MI s)[q]'hq).origin_len.val (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin := by
  obtain ⟨m, hm⟩ := (hg.zoneRowsOk q hq).origin
  have e : (zoneOf MI s q ((zoneRows MI s)[q]'hq)).1.origin = m := by
    simp only [zoneOf, nameAt_of hm, Option.getD_some]
  rw [e]; exact hm

/-- `cut_of`'s walk answers none: no cut so far, and no record row from `i`
on is a cut candidate. -/
theorem cut_of_walk_none (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (origin origin_len : Usize) (on : Dns.Name)
    (hon : NameAt (octetsOf MI s) s.octets_len.val origin.val origin_len.val on)
    {i : Usize} {acc : DnsEffect.Responder.Store.CutOf.Acc} {r : Option Usize}
    (hw : DnsEffect.Responder.Store.CutOf MI s z x a origin i acc r) (hr : r = none) :
    acc.best = none ∧ ∀ j, i.val ≤ j → ¬ CutCand MI s z on n j := by
  have hlen := recordRows_length MI hg
  induction hw with
  | done ge => exact ⟨hr, fun j hj ⟨hj', _⟩ => by omega⟩
  | @next i i1 acc acc' r lt move succ _ ih =>
    obtain ⟨hb1, hlater⟩ := ih hr
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i lt
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    have hrest : ¬ CutCand MI s z on n i.val → ∀ j, i.val ≤ j → ¬ CutCand MI s z on n j := by
      intro hnc j hj
      by_cases hji : j = i.val
      · subst hji; exact hnc
      · exact hlater j (by omega)
    match move with
    | .other (read := read) (cond := cond) .. =>
      rw [hrec, ok.injEq] at read
      subst read
      refine ⟨hb1, hrest ?_⟩
      rintro ⟨hj, y', hcc⟩
      exact cond (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hcc.zone_eq, hcc.kind_ns⟩)
    | .notCut (read := read) (octets := octets) (strict := strict) (below := below) (notBoth := notBoth) .. =>
      rw [hrec, ok.injEq] at read
      subst read
      rw [hoc, ok.injEq] at octets
      subst octets
      obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.strictly_below_rfc oc oc _ origin y.name on _ _
        hy.owner.1 hon.1 (drop_of_nameAt oc hov hy.owner) (drop_of_nameAt oc hov hon)
      obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n y.name rest _ hv hy.owner.1 hx
        (drop_of_nameAt oc hov hy.owner)
      rw [hsb, ok.injEq] at strict
      subst strict
      rw [hbb, ok.injEq] at below
      subst below
      refine ⟨hb1, hrest ?_⟩
      rintro ⟨hj, y', hcc⟩
      have hy' := hcc.rr
      rw [hy.rr, Option.some.injEq] at hy'
      subst hy'
      exact notBoth (by simp [hsbv.mpr ⟨hcc.below_origin, hcc.ne_origin⟩, hbbv.mpr hcc.above_name])
    | .lower (notBetter := notBetter) .. =>
      simp only [DnsEffect.Responder.Store.CutOf.better, hb1] at notBetter
      cases notBetter
    | .higher .. => cases hb1

/-- `cut_of` finds no cut: the name is at or below no cut of the zone. -/
theorem cut_of_none (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (hz : z.val < s.zones_len.val) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (hzl : z.val < (zoneRows MI s).length)
    (h : responder.store.Server.cut_of MI s z x a = ok none) :
    ∀ c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.cuts, ¬ Dns.Name.AtOrBelow n c := by
  obtain ⟨hzl', hzr⟩ := zone_view MI hlaw hg z hz
  obtain ⟨zr, hzr', hw⟩ := (DnsEffect.Responder.Store.cut_of_effect MI s z x a none).mp h
  rw [hzr, ok.injEq] at hzr'
  subst hzr'
  obtain ⟨-, hno⟩ := cut_of_walk_none MI hlaw hg z x a n rest hv hx _ _ _
    (origin_at MI hg z.val hzl') hw rfl
  intro c hc hnc
  obtain ⟨r, hR⟩ := (cutsOf_source _ _).source c hc
  have hr := hR.mem; have hns := hR.ns; have hro := hR.below; have hrne := hR.ne_origin
  have hrc := hR.name_eq; subst hrc
  obtain ⟨j, hj, hjz, hjr⟩ := (mem_zoneRRs MI s z.val r).mp hr
  have hk : ((recordRows MI s)[j]'hj).kind = responder.store.NS := by
    obtain ⟨hty, -⟩ := rrOf_fields hjr
    rw [kind_eq_iff, NS_val]
    have := congrArg Fin.val hty
    rw [fin16_val] at this
    rw [← this]; exact hns
  exact hno j (Nat.zero_le _) ⟨hj, r, {
      rr := hjr,
      zone_eq := UScalar.eq_of_val_eq hjz,
      kind_ns := hk,
      below_origin := hro,
      ne_origin := hrne,
      above_name := hnc }⟩

/-- `is_cut`: whether the name is a cut of the zone. -/
theorem is_cut_rfc (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : n.Valid) (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {b : Bool}
    (h : responder.store.Server.is_cut MI s z x a = ok b) :
    b = true ↔ ∃ c ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.cuts, Dns.Name.Equiv n c := by
  have hz : z.val < s.zones_len.val := zoneRows_length MI hg ▸ hzl
  cases (DnsEffect.Responder.Store.is_cut_effect MI s z x a b).mp h with
  | noCut cut =>
    have none_ := cut_of_none MI hlaw hg z hz x a n rest hv hx hzl cut
    exact ⟨nofun, fun ⟨c, hc, he⟩ => (none_ c hc (below_of_eqv he)).elim⟩
  | cut cut owned =>
    exact cut_owned_iff MI hlaw hg z hz x a n rest hv hx _ hzl
      (origin_at MI hg z.val hzl) cut owned


/-- `is_cut` of a name in the octets of the store. -/
theorem is_cut_at (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) {z at_ : Usize} (inUse : z.val < (zoneRows MI s).length) {o : Slice U8} {lim len : Nat} {n : Dns.Name}
    (octets : responder.store.Server.octets MI s = ok o) (named : NameAt (octetsOf MI s) lim at_.val len n) {b : Bool}
    (h : responder.store.Server.is_cut MI s z o at_ = ok b) : b = true ↔ ∃ c ∈ cutsAt MI s z.val, Dns.Name.Equiv n c := by
  obtain ⟨_, octets', view⟩ := octets_ok MI hlaw s
  obtain rfl := DnsEffect.Lib.ok_inj (octets'.symm.trans octets)
  rw [cutsAt_eq MI s inUse]
  exact is_cut_rfc MI hlaw hg z inUse _ at_ n _ named.1 (drop_of_nameAt _ view named) h

end DnsResponderStore

import DnsEngine.Lemmas.Responder.Store.Rows1
import DnsEngine.Effect.Responder.Store.RulesOk
import DnsEngine.Effect.Responder.Store.Storable
import DnsEngine.Effect.Responder.Store.RecordOk
import DnsEngine.Effect.Responder.Store.CutPartner
import DnsEngine.Effect.Responder.Store.DelegationData
import DnsEngine.Effect.Responder.Store.DsBelow
import DnsEngine.Effect.Responder.Store.CutOf

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

section Rows
variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- A row of zone `z` of a TYPE `K` allows, owned by `n`. -/
def AtIn (s : responder.Server M Z R B O S X) (z : Usize) (n : Dns.Name) (K : U16 → Prop) : Prop :=
  ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y,
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
    ((recordRows MI s)[j]'hj).zone = z ∧ K ((recordRows MI s)[j]'hj).kind ∧ Dns.Name.Equiv y.name n

/-- What `rules_ok` accepting says (RFC 1034 3.6.2, RFC 2181 10.1 and 5.3.2,
RFC 6672 2.4). -/
structure RulesOk (s : responder.Server M Z R B O S X) (z : Usize) (n : Dns.Name) (kind : U16) :
    Prop where
  dnameAbove : ∀ j (hj : j < (recordRows MI s).length) y,
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
    ((recordRows MI s)[j]'hj).zone = z → ((recordRows MI s)[j]'hj).kind = responder.store.DNAME →
    ¬ (Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name)
  dname : kind = responder.store.DNAME → ¬ AtIn MI s z n (· = responder.store.DNAME) ∧
    ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
      ((recordRows MI s)[j]'hj).zone = z →
      ¬ (Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n)
  cname : kind = responder.store.CNAME →
    ¬ AtIn MI s z n (fun k => ¬ Beside k.val ∧ k ≠ responder.store.CNAME) ∧
    ¬ AtIn MI s z n (· = responder.store.CNAME)
  other : kind ≠ responder.store.CNAME → ¬ Beside kind.val →
    ¬ AtIn MI s z n (· = responder.store.CNAME)
  nxt : kind = responder.store.NXT → ¬ AtIn MI s z n (· = responder.store.NXT)

theorem not_atIn_of_first (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (kk : U16) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ o, responder.store.Server.first_at MI s z x 0#usize (some kk) = ok o ∧
      (o = none → ¬ AtIn MI s z n (· = kk)) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨o, ho, hiff⟩ := first_at_spec MI hlaw hg z x 0#usize (some kk) n [] hv hy0
  refine ⟨o, ho, fun hn => ?_⟩
  rintro ⟨j, hj, y, hr⟩
  obtain ⟨hy, hz, hk, he⟩ := hr
  exact (hiff.mp hn) j hj y hy hz (fun k' hk' => by cases hk'; exact hk) he

theorem rules_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (kind : U16) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat)
    (h : responder.store.Server.rules_ok MI s z x kind = ok (.Ok ())) : RulesOk MI s z n kind := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨o1, ho1, hn1⟩ := dname_above_spec MI hlaw hg z x 0#usize n [] hv hy0
  obtain ⟨od, hod, hnd⟩ := not_atIn_of_first MI hlaw hg z x responder.store.DNAME n hv hx
  obtain ⟨oc, hoc, hnc⟩ := not_atIn_of_first MI hlaw hg z x responder.store.CNAME n hv hx
  obtain ⟨ox, hox, hnx⟩ := not_atIn_of_first MI hlaw hg z x responder.store.NXT n hv hx
  obtain ⟨b2, hb2, hnb2⟩ := below_owner_spec MI hlaw hg z x n hv hx
  obtain ⟨b3, hb3, hnb3⟩ := other_than_cname_spec MI hlaw hg z x n hv hx
  have hother : b3 = false → ¬ AtIn MI s z n (fun k => ¬ Beside k.val ∧ k ≠ responder.store.CNAME) := by
    rintro hb ⟨j, hj, y, hr⟩
    obtain ⟨hy, hz, hk12, he⟩ := hr
    exact hnb3 hb j hj y hy hz hk12.1 hk12.2 he
  cases (DnsEffect.Responder.Store.rules_ok_effect MI s z x kind _).mp h with
  | pass habove hdn hcn hnxt =>
    rw [ho1, ok.injEq] at habove
    refine { dnameAbove := hn1 habove, dname := ?_, cname := ?_, other := ?_, nxt := ?_ }
    · intro hk
      cases hdn with
      | notDname hnot => exact absurd hk hnot
      | clear _ first below =>
        rw [hod, ok.injEq] at first
        rw [hb2, ok.injEq] at below
        exact ⟨hnd first, hnb2 below⟩
    · intro hk
      cases hcn with
      | alone _ others first =>
        rw [hb3, ok.injEq] at others
        rw [hoc, ok.injEq] at first
        exact ⟨hother others, hnc first⟩
      | beside hnot _ => exact absurd hk hnot
      | free hnot _ _ => exact absurd hk hnot
    · intro hk hb
      cases hcn with
      | alone isC _ _ => exact absurd isC hk
      | beside _ hbes =>
        rw [beside_cname_eq, ok.injEq] at hbes
        exact absurd (of_decide_eq_true hbes) hb
      | free _ _ first =>
        rw [hoc, ok.injEq] at first
        exact hnc first
    · intro hk
      cases hnxt with
      | notNxt hnot => exact absurd hk hnot
      | clear _ first =>
        rw [hox, ok.injEq] at first
        exact hnx first

theorem storable_true (k : U16) (h : responder.store.storable k = ok true) :
    ZoneType k.val ∧ k.val ≠ 6 := by
  rw [DnsEffect.Responder.Store.storable_eq, ok.injEq] at h
  unfold DnsEffect.Responder.Store.storableB at h
  rw [DnsEffect.Responder.Store.SOA_eq] at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UScalar.eq_equiv] at hc
    exact ⟨{
      ne_zero := by scalar_tac, ne_opt := by scalar_tac, ne_tkey := by scalar_tac,
      ne_tsig := by scalar_tac, not_qtype := by scalar_tac }, by scalar_tac⟩

/-- What `record_ok` accepting says of the record. -/
structure RecordOkFacts (s : responder.Server M Z R B O S X) (zone : Usize)
    (owner : Slice U8) (kind : U16) (ttl : U32) (data : Slice U8) (n : Dns.Name) : Prop where
  valid : Dns.Name.Valid n
  flat : wireOf owner.val = n.flat
  kindOk : ZoneType kind.val ∧ kind.val ≠ 6
  ttlOk : ttl.val < 2 ^ 31
  inZone : ∀ (hz : zone.val < (DnsResponderRun.zoneRows MI s).length) on,
    NameAt (octetsOf MI s) s.octets_len.val
      ((DnsResponderRun.zoneRows MI s)[zone.val]'hz).origin.val
      ((DnsResponderRun.zoneRows MI s)[zone.val]'hz).origin_len.val on →
    Dns.Name.AtOrBelow n on
  notBlocked : ∀ br ∈ blockedRows MI s, ∀ m,
    NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow n m
  rules : RulesOk MI s zone n kind
  ttls : ∀ (hz : zone.val < (DnsResponderRun.zoneRows MI s).length),
    ∃ cover, responder.store.covered kind data 0#usize = ok cover ∧
      ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).class = ((DnsResponderRun.zoneRows MI s)[zone.val]'hz).class →
        ((recordRows MI s)[j]'hj).kind = kind → Dns.Name.Equiv y.name n →
        (∀ oc, responder.store.Server.octets MI s = ok oc →
          responder.store.covered kind oc ((recordRows MI s)[j]'hj).data = ok cover) →
        ((recordRows MI s)[j]'hj).ttl = ttl

theorem record_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (owner : Slice U8) (kind : U16) (ttl : U32) (data : Slice U8)
    (h : responder.store.Server.record_ok MI s zone owner kind ttl data = ok (.Ok ())) :
    ∃ n, RecordOkFacts MI s zone owner kind ttl data n := by
  cases (DnsEffect.Responder.Store.record_ok_effect MI s zone owner kind ttl data _).mp h with
  | ttl shape place notBlocked rules ttlOk =>
    cases shape with
    | @mk b1 valid storable good =>
    cases place with
    | mk read octets below =>
    obtain ⟨n, hv, hx⟩ := names_valid_true owner valid
    have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
        n.flat ++ [] := by simpa [wireOf] using hx
    cases b1
    · simp at good
    have hst := storable_true kind storable
    have httl : ttl.val < 2 ^ 31 := by
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv,
        not_le] at good
      scalar_tac
    obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
    rw [hzr, ok.injEq] at read
    subst read
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    rw [hoc, ok.injEq] at octets
    subst octets
    obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
    obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc owner oc 0#usize _ n on _ _ hv hon.1 hy0
      (drop_of_nameAt oc hov hon)
    rw [hbb, ok.injEq] at below
    subst below
    obtain ⟨bl, hbl, hblv⟩ := is_blocked_spec MI hlaw hg owner n hv hx
    rw [hbl, ok.injEq] at notBlocked
    subst notBlocked
    have hrules := rules_ok_spec MI hlaw hg zone owner kind n hv hx rules
    refine ⟨n, {
        valid := hv,
        flat := hx,
        kindOk := hst,
        ttlOk := httl,
        inZone := ?_,
        notBlocked := hblv rfl,
        rules := hrules,
        ttls := ?_ }⟩
    · intro hz' on' hon'
      rw [← nameAt_unique hon hon']
      exact hbbv.mp rfl
    · intro hz'
      exact ttl_ok_spec MI hlaw hg _ kind owner ttl data n hv hx ttlOk

theorem zone_of_row {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) {j : Nat} (hj : j < (recordRows MI s).length) :
    ∃ hz : ((recordRows MI s)[j]'hj).zone.val < (DnsResponderRun.zoneRows MI s).length,
      ((DnsResponderRun.zoneRows MI s)[((recordRows MI s)[j]'hj).zone.val]'hz).class =
        ((recordRows MI s)[j]'hj).class := by
  obtain ⟨y, hy⟩ := hg.rows _ (List.getElem_mem hj)
  have hzo := hy.zone
  cases hq : (DnsResponderRun.zoneRows MI s)[((recordRows MI s)[j]'hj).zone.val]? with
  | none => rw [hq] at hzo; cases hzo
  | some zr =>
    rw [hq, Option.map_some, Option.some.injEq] at hzo
    obtain ⟨hz, he⟩ := List.getElem?_eq_some_iff.mp hq
    exact ⟨hz, by rw [he]; exact hzo⟩

/-- `cut_partner` naming a second zone: the record is NS, the other zone is in
use, of the zone's class, and either has its origin at the owner or already
holds NS records owned by it. -/
theorem cut_partner_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (owner : Slice U8) (kind : U16) (n : Dns.Name)
    (hv : Dns.Name.Valid n) (hx : wireOf owner.val = n.flat) (other : Usize)
    (h : responder.store.Server.cut_partner MI s zone owner kind = ok (.Ok (some other))) :
    kind = responder.store.NS ∧ other ≠ zone ∧
    ∃ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length)
      (hol : other.val < (DnsResponderRun.zoneRows MI s).length),
      ((DnsResponderRun.zoneRows MI s)[other.val]'hol).class =
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class ∧
      ((∃ on, NameAt (octetsOf MI s) s.octets_len.val
          ((DnsResponderRun.zoneRows MI s)[other.val]'hol).origin.val
          ((DnsResponderRun.zoneRows MI s)[other.val]'hol).origin_len.val on ∧
          Dns.Name.Equiv on n) ∨
        AtIn MI s other n (· = responder.store.NS)) := by
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  cases (DnsEffect.Responder.Store.cut_partner_effect MI s zone owner kind _).mp h with
  | @delegated zr best outer o v found hne inner _ _ place =>
    cases found with
    | mk read closest octets =>
    rw [hzr, ok.injEq] at read
    subst read
    rw [hoc, ok.injEq] at octets
    subst octets
    obtain ⟨hbl, hbc⟩ := best_zone_some MI hlaw hg owner 0#usize _ _ closest best rfl
    simp only [bne_iff_ne, ne_eq] at hne
    rw [DnsEffect.Responder.Store.delegation_data_eq, ok.injEq] at place
    unfold DnsEffect.Responder.Store.delegationData at place
    by_cases hk : kind = responder.store.NS
    · rw [ite_t hk] at place
      simp only [core.result.Result.Ok.injEq, Option.some.injEq] at place
      subst place
      cases inner with
      | @mk zr1 _ read1 test =>
      have hbv : best.val < s.zones_len.val := by rw [← zoneRows_length MI hg]; exact hbl
      obtain ⟨hbl', hbr⟩ := zone_view MI hlaw hg best hbv
      rw [hbr, ok.injEq] at read1
      subst read1
      obtain ⟨on, hon⟩ := (hg.zoneRowsOk best.val hbl).origin
      obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
        hon.1 hv (drop_of_nameAt oc hov hon) hy0
      rw [test, ok.injEq] at hb
      subst hb
      refine ⟨hk, hne, hzl, ?_⟩
      exact ⟨hbl, hbc, Or.inl ⟨on, hon, hbiff.mp rfl⟩⟩
    · rw [ite_f hk] at place
      split at place <;> simp at place
  | @apexNs zr best o apex d found _ test hns delegates =>
    cases found with
    | mk read closest octets =>
    rw [hzr, ok.injEq] at read
    subst read
    rw [hoc, ok.injEq] at octets
    subst octets
    obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
    obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
      hon.1 hv (drop_of_nameAt oc hov hon) hy0
    rw [test, ok.injEq] at hb
    subst hb
    have hc := hns
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hd⟩ := delegating_spec MI hlaw hg zone hz _ delegates other rfl
    have hj := hd.hj
    have hy := hd.rr_eq
    have hjz := hd.zone_eq
    have hk := hd.kind_ns
    have hc2 := hd.class_eq
    have hon' := hd.origin_at
    have he := hd.name_equiv
    obtain ⟨hzo, hzoc⟩ := zone_of_row MI hg hj
    rw [hjz] at hzo
    refine ⟨hc.1, hd.ne_zone, hzl, ?_⟩
    refine ⟨hzo, ?_, Or.inr ⟨hd.j, hj, hd.rr, ?_⟩⟩
    · have := hzoc; simp only [hjz] at this; rw [this, hc2]
    · refine ⟨hy, hjz, hk, ?_⟩
      rw [nameAt_unique hon' hon] at he
      exact eqv_trans he (hbiff.mp hc.2)

/-- `ds_below`: false exactly when no DS row of zone `z` is strictly below the
name. -/
theorem ds_below_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (x : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.ds_below MI s z x = ok b ∧
      (b = false → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z → ((recordRows MI s)[j]'hj).kind = responder.store.DS →
        ¬ (Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n)) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨o, hs, hiff⟩ := DnsEffect.Responder.Store.Scan.build
    (go := DnsEffect.Responder.Store.DsBelow.Pass MI s z x)
    (hit := fun i v => v = true ∧ DnsEffect.Responder.Store.DsBelow.Hit MI s z x i)
    (miss := false)
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.DS ∧
      Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n)
    (n := s.records_len.val) (by scalar_tac)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      by_cases hc : ((((recordRows MI s)[i.val]'hil).zone = z) &&
          (((recordRows MI s)[i.val]'hil).kind = responder.store.DS)) = true
      · have hc' := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc oc x _ 0#usize y.name n _ _
          hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
        cases b
        · right
          refine ⟨?_, .miss hrec hc hoc hb⟩
          rintro ⟨h, y', hy', hr⟩
          obtain ⟨-, -, he⟩ := hr
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · left
          refine ⟨⟨hil, y, hy.rr, ?_⟩, true, ⟨rfl, .mk hrec hc hoc hb⟩, by simp⟩
          exact ⟨hc'.1, hc'.2, hbv.mp rfl⟩
      · have hc' := hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc'
        right
        refine ⟨?_, .other hrec hc⟩
        rintro ⟨h, y', -, hr⟩
        obtain ⟨hz, hk, -⟩ := hr
        exact hc' hz hk)
    s.records_len.val 0#usize (by simp)
  refine ⟨o, (DnsEffect.Responder.Store.ds_below_effect MI s z x o).mpr hs,
    fun hn j hj y hy hz hk he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, And.intro hz ⟨hk, he⟩⟩

/-- A row of zone `z` that `cut_of` may stop at for the name `n`: an NS row
owned strictly below the origin `on`, with `n` at or below its owner. -/
structure CutCandAt (s : responder.Server M Z R B O S X) (z : Usize) (on n : Dns.Name) (j : Nat)
    (hj : j < (recordRows MI s).length) (y : Dns.RR) : Prop where
  rr : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y
  zone_eq : ((recordRows MI s)[j]'hj).zone = z
  kind_ns : ((recordRows MI s)[j]'hj).kind = responder.store.NS
  below_origin : Dns.Name.AtOrBelow y.name on
  ne_origin : ¬ Dns.Name.Equiv y.name on
  above_name : Dns.Name.AtOrBelow n y.name

def CutCand (s : responder.Server M Z R B O S X) (z : Usize) (on n : Dns.Name) (j : Nat) : Prop :=
  ∃ (hj : j < (recordRows MI s).length) (y : Dns.RR), CutCandAt MI s z on n j hj y

/-- Row `j`'s owner has `l` labels. -/
def RowLabels (s : responder.Server M Z R B O S X) (j l : Nat) : Prop :=
  ∀ (hj : j < (recordRows MI s).length) y, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
    y.name.length = l

/-- The walk of `cut_of`'s loop: what it returns is a candidate row with the
fewest labels of every candidate row. -/
theorem cut_of_walk (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (origin origin_len : Usize) (on : Dns.Name)
    (hon : NameAt (octetsOf MI s) s.octets_len.val origin.val origin_len.val on)
    {i : Usize} {acc : DnsEffect.Responder.Store.CutOf.Acc} {r : Option Usize}
    (hw : DnsEffect.Responder.Store.CutOf MI s z x a origin i acc r) :
    (∀ b, acc.best = some b → CutCand MI s z on n b.val ∧ RowLabels MI s b.val acc.labels.val ∧
      ∀ j, j < i.val → CutCand MI s z on n j → ∀ l, RowLabels MI s j l → acc.labels.val ≤ l) →
    (acc.best = none → ∀ j, j < i.val → ¬ CutCand MI s z on n j) →
    ∀ b, r = some b → CutCand MI s z on n b.val ∧ ∃ lb, RowLabels MI s b.val lb ∧
      ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
  have hlen := recordRows_length MI hg
  induction hw with
  | @done i acc ge =>
    intro hsome _ b hbe
    obtain ⟨h1, h2, h3⟩ := hsome b hbe
    refine ⟨h1, acc.labels.val, h2, fun j hj l hl => h3 j ?_ hj l hl⟩
    obtain ⟨hj', -⟩ := hj
    omega
  | @next i i1 acc acc' r lt move succ _ ih =>
    intro hsome hnone
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i lt
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    have hlab : RowLabels MI s i.val y.name.length := by
      intro hj y' hy'
      have e : ((recordRows MI s)[i.val]'hj) = ((recordRows MI s)[i.val]'hil) := rfl
      rw [e, hy.rr, Option.some.injEq] at hy'; rw [hy']
    have hlab_eq : ∀ l, RowLabels MI s i.val l → l = y.name.length := fun l hl => (hl hil y hy.rr).symm
    -- the row is not a candidate: the state goes on
    have hskip : ¬ CutCand MI s z on n i.val → acc' = acc →
        ∀ b, r = some b → CutCand MI s z on n b.val ∧ ∃ lb, RowLabels MI s b.val lb ∧
          ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
      intro hnc e
      subst e
      refine ih ?_ ?_
      · intro b hb
        obtain ⟨h1, h2, h3⟩ := hsome b hb
        refine ⟨h1, h2, fun j hj hc l hl => ?_⟩
        by_cases hji : j = i.val
        · subst hji; exact absurd hc hnc
        · exact h3 j (by omega) hc l hl
      · intro hb j hj hc
        by_cases hji : j = i.val
        · subst hji; exact hnc hc
        · exact hnone hb j (by omega) hc
    -- the facts of a candidate row
    have hcand_of : ∀ {o : Slice U8} {sb bb : Bool},
        ((((recordRows MI s)[i.val]'hil).zone = z) &&
          (((recordRows MI s)[i.val]'hil).kind = responder.store.NS)) = true →
        responder.store.Server.octets MI s = ok o →
        responder.names.strictly_below o ((recordRows MI s)[i.val]'hil).owner o origin = ok sb →
        zones.below x a o ((recordRows MI s)[i.val]'hil).owner = ok bb →
        (CutCand MI s z on n i.val ↔ (sb && bb) = true) := by
      intro o sb bb hc ho hsb' hbb'
      rw [hoc, ok.injEq] at ho
      subst ho
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨sb2, hsb, hsbv⟩ := DnsResponderNames.strictly_below_rfc oc oc _ origin y.name on _ _
        hy.owner.1 hon.1 (drop_of_nameAt oc hov hy.owner) (drop_of_nameAt oc hov hon)
      obtain ⟨bb2, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n y.name rest _ hv hy.owner.1 hx
        (drop_of_nameAt oc hov hy.owner)
      rw [hsb, ok.injEq] at hsb'
      subst hsb'
      rw [hbb, ok.injEq] at hbb'
      subst hbb'
      constructor
      · rintro ⟨hj, y', hcc⟩
        have hy' := hcc.rr
        rw [hy.rr, Option.some.injEq] at hy'; subst hy'
        simp [hsbv.mpr ⟨hcc.below_origin, hcc.ne_origin⟩, hbbv.mpr hcc.above_name]
      · intro hc3
        simp only [Bool.and_eq_true] at hc3
        exact ⟨hil, y, {
          rr := hy.rr, zone_eq := hc.1, kind_ns := hc.2,
          below_origin := (hsbv.mp hc3.1).1, ne_origin := (hsbv.mp hc3.1).2,
          above_name := hbbv.mp hc3.2 }⟩
    -- the label count of a candidate row
    have hlabels : ∀ {o : Slice U8} {l : Usize}, responder.store.Server.octets MI s = ok o →
        zones.labels o ((recordRows MI s)[i.val]'hil).owner = ok l → l.val = y.name.length := by
      intro o l ho hl
      rw [hoc, ok.injEq] at ho
      subst ho
      obtain ⟨lab, hlb, hlbv⟩ := DnsEngineNames.zones_labels_rfc oc _ y.name _ hy.owner.1
        (drop_of_nameAt oc hov hy.owner)
      rw [hlb, ok.injEq] at hl
      subst hl
      exact hlbv
    cases move with
    | other read cond =>
      rw [hrec, ok.injEq] at read
      subst read
      refine hskip ?_ rfl
      rintro ⟨hj, y', hcc⟩
      exact cond (by simp [hcc.zone_eq, hcc.kind_ns])
    | notCut read cond octets strict below notBoth =>
      rw [hrec, ok.injEq] at read
      subst read
      refine hskip (fun hc => notBoth ((hcand_of cond octets strict below).mp hc)) rfl
    | lower read cond octets strict below labels notBetter =>
      rw [hrec, ok.injEq] at read
      subst read
      have hcand := (hcand_of cond octets strict below).mpr (by simp)
      have hlv := hlabels octets labels
      cases hb0 : acc.best with
      | none =>
        simp only [DnsEffect.Responder.Store.CutOf.better, hb0] at notBetter
        cases notBetter
      | some b0 =>
        simp only [DnsEffect.Responder.Store.CutOf.better, hb0, decide_eq_false_iff_not] at notBetter
        have hge : acc.labels.val ≤ y.name.length := by
          simp only [UScalar.lt_equiv, not_lt] at notBetter; omega
        refine ih ?_ (fun hb => by rw [hb0] at hb; cases hb)
        intro b hb
        obtain ⟨h1, h2, h3⟩ := hsome b hb
        refine ⟨h1, h2, fun j hj hcj l hl => ?_⟩
        by_cases hji : j = i.val
        · subst hji; rw [hlab_eq l hl]; exact hge
        · exact h3 j (by omega) hcj l hl
    | higher read cond octets strict below labels isBetter =>
      rw [hrec, ok.injEq] at read
      subst read
      have hcand := (hcand_of cond octets strict below).mpr (by simp)
      have hlv := hlabels octets labels
      -- every candidate before has at least as many labels
      have hle : ∀ j, j < i.val → CutCand MI s z on n j → ∀ l', RowLabels MI s j l' →
          y.name.length ≤ l' := by
        intro j hj hcj l' hl'
        cases hb0 : acc.best with
        | none => exact absurd hcj (hnone hb0 j hj)
        | some b0 =>
          simp only [DnsEffect.Responder.Store.CutOf.better, hb0, decide_eq_true_eq] at isBetter
          have hlt2 : y.name.length < acc.labels.val := by
            simp only [UScalar.lt_equiv] at isBetter; omega
          have := (hsome b0 hb0).2.2 j hj hcj l' hl'
          omega
      refine ih ?_ (fun hb => by simp at hb)
      intro b hb
      simp only [Option.some.injEq] at hb
      subst hb
      dsimp only
      refine ⟨hcand, by rw [hlv]; exact hlab, fun j hj hcj l hl => ?_⟩
      rw [hlv]
      by_cases hji : j = i.val
      · subst hji; rw [hlab_eq l hl]
      · exact hle j (by omega) hcj l hl

/-- `cut_of_walk` from any record row, for the callers that still name the
loop. -/
theorem cut_of_loop_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (origin origin_len : Usize) (on : Dns.Name)
    (hon : NameAt (octetsOf MI s) s.octets_len.val origin.val origin_len.val on) :
    ∀ k (best : Option Usize) (bl i : Usize) r, s.records_len.val - i.val ≤ k →
      (∀ b, best = some b → CutCand MI s z on n b.val ∧ RowLabels MI s b.val bl.val ∧
        ∀ j, j < i.val → CutCand MI s z on n j → ∀ l, RowLabels MI s j l → bl.val ≤ l) →
      (best = none → ∀ j, j < i.val → ¬ CutCand MI s z on n j) →
      responder.store.Server.cut_of_loop MI s z x a origin best bl i = ok r →
      ∀ b, r = some b → CutCand MI s z on n b.val ∧ ∃ lb, RowLabels MI s b.val lb ∧
        ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
  intro _ best bl i r _ hsome hnone h
  exact cut_of_walk MI hlaw hg z x a n rest hv hx origin origin_len on hon
    ((DnsEffect.Responder.Store.cut_of_loop_effect_from MI s z x a origin best bl i r).mp h)
    hsome hnone

/-- `cut_of` of zone `z` for the name: what it returns is a candidate row
below the zone's origin with the fewest labels of every candidate row. -/
theorem cut_of_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (hz : z.val < s.zones_len.val) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (on : Dns.Name) (hzl : z.val < (DnsResponderRun.zoneRows MI s).length)
    (hon : NameAt (octetsOf MI s) s.octets_len.val
      ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).origin.val
      ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).origin_len.val on)
    (r : Option Usize) (h : responder.store.Server.cut_of MI s z x a = ok r) :
    ∀ b, r = some b → CutCand MI s z on n b.val ∧ ∃ lb, RowLabels MI s b.val lb ∧
      ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
  obtain ⟨zr, hzr', hw⟩ := (DnsEffect.Responder.Store.cut_of_effect MI s z x a r).mp h
  obtain ⟨hzl', hzr⟩ := zone_view MI hlaw hg z hz
  rw [hzr, ok.injEq] at hzr'
  subst hzr'
  exact cut_of_walk MI hlaw hg z x a n rest hv hx _ _ on hon hw
    (fun _ hb => by simp at hb) (fun _ j hj => by simp at hj)

theorem take_set_succ {α : Type} (l : List α) (i : Nat) (a : α) (h : i < l.length) :
    (l.set i a).take (i + 1) = l.take i ++ [a] := by
  rw [List.take_add_one, List.getElem?_set_self h]
  simp [List.take_set_of_le (Nat.le_refl i)]

/-- The octets after `append` of a name: kept below the old mark, the name
there. -/
theorem frame_of_append {o o' : Dns.Bytes} {mark : Nat} {x : Dns.Bytes}
    (h : o' = o.take mark ++ x ++ o.drop (mark + x.length)) (hm : mark + x.length ≤ o.length) :
    Frame o o' mark ∧ o'.length = o.length ∧ Dns.slice o' mark x.length = x := by
  have hl : o'.length = o.length := by
    rw [h]; simp only [List.length_append, List.length_take, List.length_drop]; omega
  refine ⟨⟨by omega, by omega, ?_⟩, hl, ?_⟩
  · rw [h, List.append_assoc, List.take_append_of_le_length (by simp; omega),
      List.take_take, Nat.min_self]
  · rw [h, Dns.slice, List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
    have hm' : (o.take mark).length = mark := by simp; omega
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_append_of_le_length (le_refl _),
      List.take_of_length_le (le_refl _)]


end Rows


end DnsResponderStore

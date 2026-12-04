import DnsEngine.Lemmas.Responder.Store.Rows1

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

section Rows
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
  rintro ⟨j, hj, y, ⟨hy, hz, hk, he⟩⟩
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
  unfold responder.store.Server.rules_ok at h
  simp only [ho1, hod, hoc, hox, hb2, hb3, bind_ok, beside_cname_eq] at h
  have hother : b3 = false → ¬ AtIn MI s z n (fun k => ¬ Beside k.val ∧ k ≠ responder.store.CNAME) := by
    rintro hb ⟨j, hj, y, ⟨hy, hz, ⟨hk1, hk2⟩, he⟩⟩
    exact hnb3 hb j hj y hy hz hk1 hk2 he
  cases o1
  swap
  · simp at h
  try simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  refine { dnameAbove := hn1 rfl, dname := ?_, cname := ?_, other := ?_, nxt := ?_ }
  · intro hk
    simp only [hk, ↓reduceIte] at h
    cases od
    swap
    · simp at h
    cases b2
    swap
    · simp at h
    exact ⟨hnd rfl, hnb2 rfl⟩
  · intro hk
    have hkd : kind ≠ responder.store.DNAME := by
      intro he; rw [he] at hk; have := congrArg UScalar.val hk; rw [DNAME_val, CNAME_val] at this; omega
    simp only [hkd, hk, ↓reduceIte] at h
    cases b3
    swap
    · simp at h
    cases oc
    swap
    · simp at h
    exact ⟨hother rfl, hnc rfl⟩
  · intro hk hb
    by_cases hkd : kind = responder.store.DNAME
    · simp only [hkd, ↓reduceIte] at h
      cases od
      swap
      · simp at h
      cases b2
      swap
      · simp at h
      rw [← hkd] at h
      simp only [hk, ↓reduceIte, hb, decide_false, Bool.false_eq_true] at h
      cases oc
      swap
      · simp at h
      exact hnc rfl
    · simp only [hkd, hk, ↓reduceIte, hb, decide_false, Bool.false_eq_true] at h
      cases oc
      swap
      · simp at h
      exact hnc rfl
  · intro hk
    have hkd : kind ≠ responder.store.DNAME := by
      intro he; rw [he] at hk; have := congrArg UScalar.val hk; rw [DNAME_val, NXT_val] at this; omega
    have hkc : kind ≠ responder.store.CNAME := by
      intro he; rw [he] at hk; have := congrArg UScalar.val hk; rw [CNAME_val, NXT_val] at this; omega
    have hb : Beside kind.val := by rw [hk, NXT_val]; unfold Beside; omega
    simp only [hkd, hkc, ↓reduceIte, hb, decide_true, hk] at h
    cases ox
    swap
    · simp at h
    exact hnx rfl

theorem storable_true (k : U16) (h : responder.store.storable k = ok true) :
    ZoneType k.val ∧ k.val ≠ 6 := by
  unfold responder.store.storable responder.store.SOA at h
  split at h
  · simp at h
  · rename_i hc
    simp only [ok.injEq, Bool.or_eq_true, decide_eq_true_eq] at h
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
  unfold responder.store.Server.record_ok at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  obtain ⟨n, hv, hx⟩ := names_valid_true owner hb
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  have hst := storable_true kind hb1
  split at h
  · simp at h
  rename_i hc
  have httl : ttl.val < 2 ^ 31 := by
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv,
      not_le] at hc
    scalar_tac
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc owner oc 0#usize _ n on _ _ hv hon.1 hy0
    (drop_of_nameAt oc hov hon)
  simp only [hzr, hoc, hbb, bind_ok] at h
  cases bb
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨bl, hbl, hblv⟩ := is_blocked_spec MI hlaw hg owner n hv hx
  simp only [hbl, bind_ok] at h
  cases bl
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    have hrules := rules_ok_spec MI hlaw hg zone owner kind n hv hx (by cases u; exact hr)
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
      exact ttl_ok_spec MI hlaw hg _ kind owner ttl data n hv hx h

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
  unfold responder.store.Server.cut_partner at h
  simp only [hzr, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hbz := best_zone_spec MI hlaw hg owner 0#usize _ (s.zones_len.val + 1) none 0#usize 0#usize o
    (by omega) (by simp) ho
  cases o with
  | none => simp at h
  | some best =>
    obtain ⟨hbl, hbc⟩ := hbz best rfl
    simp only [hoc, bind_ok] at h
    split at h
    · rename_i hne
      simp only [bne_iff_ne, ne_eq] at hne
      have hbv : best.val < s.zones_len.val := by rw [← zoneRows_length MI hg]; exact hbl
      obtain ⟨hbl', hbr⟩ := zone_view MI hlaw hg best hbv
      obtain ⟨on, hon⟩ := (hg.zoneRowsOk best.val hbl).origin
      obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
        hon.1 hv (drop_of_nameAt oc hov hon) hy0
      simp only [hbr, hb, bind_ok] at h
      cases b
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => simp at h
      | some outer =>
        simp only at h
        split at h
        · unfold responder.store.delegation_data at h
          split at h
          · rename_i hk
            simp only [ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at h
            subst h
            exact ⟨hk, hne, hzl, ⟨hbl, hbc, Or.inl ⟨on, hon, hbiff.mp rfl⟩⟩⟩
          · split at h <;> simp at h
        · simp at h
    · rename_i heq
      simp only [bne_iff_ne, ne_eq, not_not] at heq
      obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
      obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
        hon.1 hv (drop_of_nameAt oc hov hon) hy0
      simp only [hb, bind_ok] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
        simp only [ok.injEq, core.result.Result.Ok.injEq] at h
        subst h
        obtain ⟨_hd⟩ := delegating_spec MI hlaw hg zone hz _ ho2 other rfl
        have hzl2 := _hd.hzl; let j := _hd.j; have hj := _hd.hj; let y := _hd.rr; let on' := _hd.origin
        have hy := _hd.rr_eq; have hjz := _hd.zone_eq; have hne := _hd.ne_zone
        have hk := _hd.kind_ns; have hc2 := _hd.class_eq; have hon' := _hd.origin_at; have he := _hd.name_equiv
        obtain ⟨hzo, hzoc⟩ := zone_of_row MI hg hj
        rw [hjz] at hzo
        refine ⟨hc.1, hne, hzl, ⟨hzo, ?_, Or.inr ⟨j, hj, y, ⟨hy, hjz, hk, ?_⟩⟩⟩⟩
        · have := hzoc; simp only [hjz] at this; rw [this, hc2]
        · rw [nameAt_unique hon' hon] at he
          exact eqv_trans he (hbiff.mp hc.2)
      · simp at h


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
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.records_len.val
    (responder.store.Server.ds_below_loop MI s z x) false
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.DS ∧
      Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n) (fun _ _ => True)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.ds_below_loop.eq_1 MI s z x i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.ds_below_loop MI s z x) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc oc x _ 0#usize y.name n _ _
          hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', ⟨-, -, he⟩⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, y, hy.rr, ⟨hc.1, hc.2, hbv.mp rfl⟩⟩, true, hf, ⟨by simp, trivial⟩⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, ⟨hz, hk, -⟩⟩
        exact hc hz hk)
    (by
      intro i hi
      have hf := responder.store.Server.ds_below_loop.eq_1 MI s z x i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, fun hn j hj y hy hz hk he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, ⟨hz, hk, he⟩⟩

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

/-- `cut_of_loop`: what it returns is a candidate row with the fewest labels
of every candidate row. -/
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
  have hlen := recordRows_length MI hg
  have hfin : ∀ (best : Option Usize) (bl i : Usize), s.records_len.val ≤ i.val →
      (∀ b, best = some b → CutCand MI s z on n b.val ∧ RowLabels MI s b.val bl.val ∧
        ∀ j, j < i.val → CutCand MI s z on n j → ∀ l, RowLabels MI s j l → bl.val ≤ l) →
      ∀ b, best = some b → CutCand MI s z on n b.val ∧ ∃ lb, RowLabels MI s b.val lb ∧
        ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
    intro best bl i hi hb b hbe
    obtain ⟨h1, h2, h3⟩ := hb b hbe
    refine ⟨h1, bl.val, h2, fun j hj l hl => h3 j ?_ hj l hl⟩
    obtain ⟨hj', -⟩ := hj
    omega
  intro k
  induction k with
  | zero =>
    intro best bl i r hk hsome hnone h
    rw [responder.store.Server.cut_of_loop] at h
    have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    exact hfin best bl i (by omega) hsome
  | succ k ih =>
    intro best bl i r hk hsome hnone h
    rw [responder.store.Server.cut_of_loop] at h
    by_cases hlt : i < s.records_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact hfin best bl i (by simpa using hlt) hsome
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
    obtain ⟨⟨b1, l1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, hrec⟩ := bind_eq_ok h
    have hi1v := add_val hi1
    have hi1' : i1.val = i.val + 1 := by simpa using hi1v
    have hlab : RowLabels MI s i.val y.name.length := by
      intro hj y' hy'
      have e : ((recordRows MI s)[i.val]'hj) = ((recordRows MI s)[i.val]'hil) := rfl
      rw [e, hy.rr, Option.some.injEq] at hy'; rw [hy']
    have hlab_eq : ∀ l, RowLabels MI s i.val l → l = y.name.length := fun l hl => (hl hil y hy.rr).symm
    -- the row is not a candidate: the state goes on
    have hskip : ¬ CutCand MI s z on n i.val → best = b1 → bl = l1 →
        ∀ b, r = some b → CutCand MI s z on n b.val ∧ ∃ lb, RowLabels MI s b.val lb ∧
          ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
      intro hnc e1 e2
      refine ih b1 l1 i1 r (by omega) ?_ ?_ hrec
      · intro b hb
        rw [← e1] at hb
        obtain ⟨h1, h2, h3⟩ := hsome b hb
        refine ⟨h1, e2 ▸ h2, fun j hj hc l hl => ?_⟩
        by_cases hji : j = i.val
        · subst hji; exact absurd hc hnc
        · exact e2 ▸ h3 j (by omega) hc l hl
      · intro hb j hj hc
        rw [← e1] at hb
        by_cases hji : j = i.val
        · subst hji; exact hnc hc
        · exact hnone hb j (by omega) hc
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨o1, ho1, hp⟩ := bind_eq_ok hp
      rw [hoc, ok.injEq] at ho1
      subst ho1
      obtain ⟨c1, hc1, hp⟩ := bind_eq_ok hp
      obtain ⟨c2, hc2, hp⟩ := bind_eq_ok hp
      obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.strictly_below_rfc oc oc _ origin y.name on _ _
        hy.owner.1 hon.1 (drop_of_nameAt oc hov hy.owner) (drop_of_nameAt oc hov hon)
      obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n y.name rest _ hv hy.owner.1 hx
        (drop_of_nameAt oc hov hy.owner)
      rw [hsb, ok.injEq] at hc1; subst hc1
      rw [hbb, ok.injEq] at hc2; subst hc2
      split at hp
      · rename_i hc3
        simp only [Bool.and_eq_true] at hc3
        have hcand : CutCand MI s z on n i.val :=
          ⟨hil, y, {
            rr := hy.rr, zone_eq := hc.1, kind_ns := hc.2,
            below_origin := (hsbv.mp hc3.1).1, ne_origin := (hsbv.mp hc3.1).2,
            above_name := hbbv.mp hc3.2 }⟩
        obtain ⟨lab, hlb, hlbv⟩ := DnsEngineNames.zones_labels_rfc oc _ y.name _ hy.owner.1
          (drop_of_nameAt oc hov hy.owner)
        obtain ⟨l2, hl2, hp⟩ := bind_eq_ok hp
        rw [hlb, ok.injEq] at hl2; subst hl2
        -- taking the row as the new best
        have htake : (∀ j, j < i.val → CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lab.val ≤ l) →
            b1 = some i → l1 = lab → ∀ b, r = some b → CutCand MI s z on n b.val ∧ ∃ lb,
              RowLabels MI s b.val lb ∧ ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
          intro hle e1 e2
          refine ih b1 l1 i1 r (by omega) ?_ (fun hb => by rw [e1] at hb; cases hb) hrec
          intro b hb
          rw [e1, Option.some.injEq] at hb; subst hb
          refine ⟨hcand, by rw [e2, hlbv]; exact hlab, fun j hj hcj l hl => ?_⟩
          rw [e2]
          by_cases hji : j = i.val
          · subst hji; rw [hlab_eq l hl, hlbv]
          · exact hle j (by omega) hcj l hl
        cases best with
        | none =>
          simp only [bind_ok, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
          exact htake (fun j hj hcj => absurd hcj (hnone rfl j hj)) hp.1.symm hp.2.symm
        | some b0 =>
          simp only [bind_ok] at hp
          by_cases hbt : lab < bl
          · simp only [hbt, decide_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
            have hlt2 : lab.val < bl.val := by simpa using hbt
            refine htake (fun j hj hcj l hl => ?_) hp.1.symm hp.2.symm
            have := (hsome b0 rfl).2.2 j hj hcj l hl
            omega
          · simp only [hbt, decide_false, Bool.false_eq_true, ↓reduceIte, ok.injEq,
              Prod.mk.injEq] at hp
            have hge : bl.val ≤ lab.val := by
              simp only [UScalar.lt_equiv, not_lt] at hbt; exact hbt
            refine ih b1 l1 i1 r (by omega) ?_ (fun hb => by rw [← hp.1] at hb; cases hb) hrec
            intro b hb
            rw [← hp.1] at hb
            obtain ⟨h1, h2, h3⟩ := hsome b hb
            refine ⟨h1, hp.2 ▸ h2, fun j hj hcj l hl => ?_⟩
            rw [← hp.2]
            by_cases hji : j = i.val
            · subst hji; rw [hlab_eq l hl, ← hlbv]; exact hge
            · exact h3 j (by omega) hcj l hl
      · rename_i hc3
        rw [ok.injEq, Prod.mk.injEq] at hp
        refine hskip ?_ hp.1 hp.2
        rintro ⟨hj, y', hcc⟩
        have hy' := hcc.rr
        rw [hy.rr, Option.some.injEq] at hy'; subst hy'
        exact hc3 (by simp [hsbv.mpr ⟨hcc.below_origin, hcc.ne_origin⟩, hbbv.mpr hcc.above_name])
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      rw [ok.injEq, Prod.mk.injEq] at hp
      refine hskip ?_ hp.1 hp.2
      rintro ⟨hj, y', hcc⟩
      exact hc hcc.zone_eq hcc.kind_ns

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

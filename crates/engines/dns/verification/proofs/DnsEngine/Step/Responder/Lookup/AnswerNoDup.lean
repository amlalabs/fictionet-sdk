import DnsEngine.Lemmas.Responder.Lookup.AnswerNoDupBase
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Store.SpecFields
import DnsEngine.Lemmas.Responder.Lookup.NoDup
import DnsEngine.Lemmas.Responder.Lookup.ClassInv
import DnsEngine.Lemmas.Responder.Store.SameData
import DnsEngine.Effect.Responder.Resolve.Closest
import DnsEngine.Effect.Responder.Resolve.Absent
import DnsEngine.Effect.Responder.Resolve.Wildcard

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupNoDup (ND nd_snoc nodup_rows)
open DnsResponderLookupNegative (AInv NameIs AtSrc)

namespace DnsResponderLookupAnswerNoDup
variable {M Z R B O S X : Type}

section Absent

open DnsResponderLookupNegative DnsResponderLookupAbsent

/-- `absent` on the name `m` of zone `z`, no RR of the answer section the
same RR as a copy of a row of `z` owned by `m`: no two copies of one RR in
the answer section after it. -/
theorem absent_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (hnd : ND A) (z : Usize) (hz : z.val < s.zones_len.val)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (ask : responder.Ask)
    (hap : Apart MI s z m A) {r s' rp'}
    (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    ∀ stp, r = .Ok stp → (∀ a l, stp ≠ .Missing a l) →
      ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  intro stp hstp hnm
  subst hstp
  cases absent_finds MI hlaw hI z at_ len m hm ask h with
  | none _ keeps inv nx =>
    have hn := nxdomain_spec MI hlaw inv z at_ len (by rwa [DnsResponderLookupBuilt.Keeps.zones_len keeps]) ask nx
    cases stp with
    | Done => exact ⟨_, A, (hn.1 rfl).1, hnd⟩
    | Next a l => exact absurd rfl (hn.2 a l)
    | Missing a l => exact absurd rfl (hnm a l)
  | star encloser _ staged wild =>
    obtain @⟨_, _, _, _, _, _, _, walk⟩ := (DnsEffect.Responder.Resolve.wildcard_effect ..).mp wild
    obtain ⟨_, rfl⟩ := staged.stage
    obtain ⟨_, rfl, -⟩ := staged.staged
    exact wildcard_walk_nd MI hlaw m _ A walk hz staged.named staged.star (valid_star hm.1 encloser.pos encloser.le).1
      (apart_keeps staged.moves.keeps hap) ⟨[], by simpa using staged.inv, by simpa using hnd, nofun⟩ _ rfl

end Absent

/-! ## The walk -/

section Walk

open DnsResponderLift DnsResponderLookupDone DnsResponderLookupNegative DnsResponderLookupContent
open DnsResponderLookupMisc (TInv NoC not_copied one_name_ttl)

/-- One `one_name` call from `TInv` with no two copies of one RR in the
answer section keeps it so. -/
theorem one_name_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    {A : List Dns.RR} {first : Bool} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {at_ len : Usize} (hT : TInv MI config held Zs A first s rp at_ len) (hnd : ND A) (ask : responder.Ask)
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    ∀ stp, r = .Ok stp → (∀ a l, stp ≠ .Missing a l) →
      ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  intro stp hstp hnm
  subst hstp
  have _hs8 := hT; have hAI := _hs8.ainv; have hzs := _hs8.zones; have hrc := _hs8.rcode
  obtain ⟨m, hmv, hml, hmat⟩ := _hs8.named; have hfst := _hs8.fst; have hone := _hs8.one
  have hkind := _hs8.kind
  have hg := hAI.good
  have hAh : ∀ b1 : Bool, AInv MI config held .Answer A s { rp with aa := b1 } := fun b1 =>
    hAI.head rp.rcode b1 rp.blocked
  have noc : (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) → NoC A m := by
    intro hfr
    rcases hfr with hf | hf
    · rw [hfst hf]; intro c hc; cases hc
    · intro c hc h5 he
      have := (DnsResponderLookupExact.followed_spec MI hlaw hAI at_ m hmv hmat hf).mpr ⟨c, hc, h5, he⟩
      cases this
  have hon := one_name_cases MI s rp at_ len first ask h stp rfl
  cases hon with
  | loop hf hfo => exact ⟨_, A, hAI.head responder.write.SERVFAIL rp.aa rp.blocked, hnd⟩
  | outsideFirst hf hst hbz hout =>
    obtain ⟨hs1, st', bl, _hr7⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
    obtain ⟨hst', -, hrp⟩ := _hr7
    rw [hs1]
    have hI1 : AInv MI config held .Answer A s rp' := by
      rw [hrp]
      cases bl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hAI.head responder.write.REFUSED rp.aa rp.blocked
      · simp only [↓reduceIte]
        exact hAI.head responder.write.NXDOMAIN rp.aa true
    exact ⟨_, A, hI1, hnd⟩
  | outsideLater hf hfo hst hbz => exact ⟨_, A, hAI, hnd⟩
  | referral hfr hst hbz hz hcut hat hnds href =>
    obtain ⟨-, -, -, hI'⟩ := referral_ainv MI hlaw hAI (by simp [rank]) _ _ href
    exact ⟨_, A, hI' rfl, hnd⟩
  | dsNode hfr hst hbz hz hcut hat hds hnd' =>
    rename_i st best z cut
    exact node_nd MI hlaw (hAh (first || rp.aa)) hnd z at_ len
      (ds_zone_lt MI best (best_zone_lt MI hlaw hg st at_ _ best hbz) _ _ z hz) m hmv hmat (noc hfr) hnd' stp rfl
  | node hfr hst hbz hz hcut hex hnd' =>
    rename_i st best z
    exact node_nd MI hlaw (hAh (first || rp.aa)) hnd z at_ len
      (ds_zone_lt MI best (best_zone_lt MI hlaw hg st at_ _ best hbz) _ _ z hz) m hmv hmat (noc hfr) hnd' stp rfl
  | ent hfr hst hbz hz hcut hex hne hneg =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hg st at_ _ best hbz) _ _ z hz
    exact ⟨_, A, ((negative_ainv MI hlaw (hAh (first || rp.aa)) (by simp [rank]) z hzl _ hneg).2 rfl).1, hnd⟩
  | dname hfr hst hbz hz hcut hex hne hdab hdn =>
    rename_i st best z d
    have hnc := noc hfr
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
    obtain ⟨hj0, y0, _hdas⟩ := dname_above_some MI hlaw hg z st at_ m rest hmv hrest d hdab
    have hdl := _hdas.in_records; have hrr0 := _hdas.rr_eq; have hzz := _hdas.zone_eq; have hkk := _hdas.kind_dname
    have hmy0 := _hdas.at_or_below
    obtain ⟨hil, y, t, _hda⟩ :=
      DnsResponderLookupExact.dname_ainv MI hlaw (hAh (first || rp.aa)) d at_ len hdl (fun hj => hkk) m hmv hml
        hmat hdn
    have hyr := _hda.rr_eq; have hyt := _hda.rdata_eq; have htv := _hda.target_valid; have hy39 := _hda.type_dname
    have hdone := _hda.on_done; have hnext := _hda.on_next
    have hrcx : ({ rp with aa := first || rp.aa } : responder.write.Reply).rcode ≠ responder.write.YXDOMAIN := by
      show rp.rcode ≠ _; rw [hrc]; exact noerror_ne_yx
    have hc5 : (DnsResponderLookupExact.synthCname m y t).type.val = 5 := by
      unfold DnsResponderLookupExact.synthCname; rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]
    have hsyn : ∀ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) → ND A1 →
        ND (A1 ++ [DnsResponderLookupExact.synthCname m y t]) := by
      intro A1 hA1 h1
      refine nd_snoc h1 fun a ha hsr => ?_
      have ha5 : a.type.val = 5 := by
        rw [(DnsResponderStore.sameRRSet_iff.mp hsr.1).type]; exact hc5
      rcases hA1 with ⟨rfl, -⟩ | rfl
      · exact hnc a ha ha5 hsr.1.1
      · rcases List.mem_append.mp ha with ha | ha
        · exact hnc a ha ha5 hsr.1.1
        · rw [List.mem_singleton] at ha; subst ha; rw [hy39] at ha5; cases ha5
    cases stp with
    | Done =>
      obtain ⟨A1, hDd⟩ := hdone rfl
      have hA1 := hDd.answer
      have hout := hDd.out
      rcases hout with hL | hS
      · have hI1 := hL.inv; have hyx := hL.rcode
        exact ⟨_, A1, hI1, dname_A1 MI hlaw (hAh (first || rp.aa)) hnd hrcx d at_ len hdl hdn hyr hA1
          (x := DnsResponderLookupExact.synthCname m y t) (Or.inl ⟨hI1, hyx⟩)⟩
      · have hsh := hS.head; have hI1 := hS.inv
        exact ⟨_, _, hI1, hsyn A1 hA1 (dname_A1 MI hlaw (hAh (first || rp.aa)) hnd hrcx d at_ len hdl hdn hyr hA1
          (Or.inr ⟨hI1, hsh.1⟩))⟩
    | Next a l =>
      have hDn312 := hnext a l rfl
      obtain ⟨A1, hDn312c⟩ := hDn312
      have hA1 := hDn312c.answer
      have hsh := hDn312c.head
      have hI1 := hDn312c.inv
      exact ⟨_, _, hI1, hsyn A1 hA1 (dname_A1 MI hlaw (hAh (first || rp.aa)) hnd hrcx d at_ len hdl hdn hyr hA1
        (Or.inr ⟨hI1, hsh.1⟩))⟩
    | Missing a l => exact absurd rfl (hnm a l)
  | absent hfr hst hbz hz hcut hex hne hdab habs =>
    rename_i st best z
    have hnc := noc hfr
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
    obtain ⟨-, hzl, -, hcont⟩ := DnsResponderLookupChain.inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hmv
      hrest hbz hz hcut
    have hzlen : z.val < s.zones_len.val := by
      rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
    have hnex := DnsResponderLookupChain.not_exists_of MI hlaw hg z hzl st at_ m rest hmv hrest hne
    have hap : Apart MI s z m A := fun a ha j hj y hy hyz =>
      not_copied hg hnc (hzs ▸ hkind) hzl hcont hnex a ha y ((DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩)
    exact absent_nd MI hlaw (hAh (first || rp.aa)) hnd z hzlen at_ len m ⟨hmv, hml, hmat⟩ ask hap habs stp rfl hnm

/-- A completed walk from `TInv` with no two copies of one RR in the answer
section ends with none. -/
theorem follows_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
    {ask : responder.Ask} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hF : Follows MI ask s rp at_ len first s' rp') :
    ∀ {A}, TInv MI config held Zs A first s rp at_ len → ND A → ∀ L, Built MI s' rp' L → ND L.an := by
  induction hF with
  | done h =>
    intro A hT hnd L hb
    obtain ⟨ph, A', hI', hnd'⟩ := one_name_nd MI hlaw hT hnd _ h _ rfl (fun _ _ h => by cases h)
    have _hs1 := hI'; obtain ⟨L', hR415⟩ := _hs1.rows; have hb' := hR415.built; have ha' := hR415.an
    rw [built_unique hb hb', ha']; exact hnd'
  | next h1 _ ih =>
    intro A hT hnd
    obtain ⟨A1, hT1⟩ := (one_name_ttl MI hlaw hT _ h1).2 _ _ rfl
    obtain ⟨ph, A', hI', hnd'⟩ := one_name_nd MI hlaw hT hnd _ h1 _ rfl (fun _ _ h => by cases h)
    have e := DnsResponderLookupSets.ainv_eq hT1.ainv hI'
    subst e
    exact ih hT1 hnd'

end Walk

/-- RFC 2181 5 for the answer section of every complete answer: no RR
there twice (`DnsResponderLookupMeets.AnswerNoDup`, the premise of
`DnsResponderLookupMeets.done_noDup`). -/
theorem done_answerNoDup (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    DnsResponderLookupMeets.AnswerNoDup MI := by
  intro config s any query ask m q Q asked t len1 s1 self1 rp1 L hc
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  have hg := hc.good; have hd := hc.decode; have hq1 := hc.question_eq; have hcls := hc.class_ok
  have hid := hc.id_eq; have hfl := hc.flags_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq
  have ht := hc.stage_ref; have hlen1 := hc.qname_len; have hl1 := hc.stage_len_eq; have hat1 := hc.qname_at
  have hfol := hc.follow_ok; have hb := hc.built; have hf := hc.all_from
  exact follows_nd MI hlaw hF {
    ainv := I0,
    zones := rfl,
    rcode := hrc0,
    named := ⟨_, hn0⟩,
    fst := (fun _ => rfl),
    one := (fun a ha => by cases ha),
    kind := (fun a ha => by cases ha) } List.Pairwise.nil L hb

end DnsResponderLookupAnswerNoDup


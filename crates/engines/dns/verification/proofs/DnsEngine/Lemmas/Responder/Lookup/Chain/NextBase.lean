import DnsEngine.Lemmas.Responder.Lookup.Chain.Done
import DnsEngine.Lemmas.Responder.MessageFields

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupExact

namespace DnsResponderLookupChain
variable {M Z R B O S X : Type}

section Done2

variable (MI : responder.Memory M Z R B O S X)

variable {config : responder.Config} {held : List Dns.RR} {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)}
  {q : Dns.Message} {qn : Dns.Question} {V : List Dns.Name} {A : List Dns.RR} {m : Dns.Name} {first : Bool}
  {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}

/-- The name of the walk lies in the stage. -/
theorem name_in (hlaw : DnsResponderArena.MemoryLawful MI) (hm : DnsResponderLookupNegative.NameIs MI s rp at_ len m)
    {L : Nat} (hL : StageLen MI s L) : at_.val + len.val ≤ L ∧ len.val ≤ 65535 := by
  obtain ⟨st, _, hLw13⟩ := hlaw.stage s.arenas.stage; have hst := hLw13.as_ref
  have h1 := DnsResponderLookupBuilt.at_len (hm.2.2 st hst) (DnsResponderLookupExact.flat_pos m)
  have h2 := hL st hst
  have h3 : m.flat.length ≤ 255 := by rw [DnsResponderStore.flat_length]; exact hm.1.2
  simp only [wireOf, List.length_map, List.length_take] at h1
  have : st.length = st.val.length := rfl
  rw [hm.2.1]; omega

theorem synthCname_type (m : Dns.Name) (y : Dns.RR) (t : Dns.Name) : (synthCname m y t).type.val = Dns.RRType.cname := by
  unfold synthCname; rw [fin16_val, CNAME_val]; rfl

/-- The CNAME that the server makes from a DNAME is the one of RFC 6672, section 3.1. -/
theorem synthCname_made {y : Dns.RR} {m t : Dns.Name} (type : y.type.val = 39) (rdata : y.rdata = .fields [] [t] [])
    (below : Dns.Name.AtOrBelow m y.name) (other : ¬ Dns.Name.Equiv m y.name) (valid : Dns.Name.Valid (m.take (m.length - y.name.length) ++ t)) :
    Dns.CnameSynthesizable y (synthCname m y t) :=
  ⟨type, synthCname_type m y t, rfl, t, _, rdata, rfl, _, by rw [synthCname, dnameSubstitute_below below other]; simp [valid.2], eqv_refl _⟩

/-- A copy of the DNAME `y` the name `m` is too long below. -/
structure YxWitness (x y : Dns.RR) (m t : Dns.Name) : Prop where
  type_dname : x.type.val = 39
  rclass_eq : x.rclass = y.rclass
  at_or_below : Dns.Name.AtOrBelow m x.name
  ne_name : ¬ Dns.Name.Equiv m x.name
  rdata_eq : x.rdata = .fields [] [t] []
  sub_yxdomain : m.dnameSubstitute x.name t = .yxdomain

theorem yx_witness {x y : Dns.RR} {m t : Dns.Name} (hs : Dns.SameRR x y) (hyt : y.rdata = .fields [] [t] [])
    (hy39 : y.type.val = 39) (hmy : Dns.Name.AtOrBelow m y.name) (hne : ¬ Dns.Name.Equiv m y.name)
    (hsub : m.dnameSubstitute y.name t = .yxdomain) :
    YxWitness x y m t := by
  obtain ⟨⟨hn, hc, ht, ⟨-, -⟩⟩, hd⟩ := hs
  have hmx : Dns.Name.AtOrBelow m x.name := below_congr (eqv_refl _) (eqv_symm hn) hmy
  have hnx : ¬ Dns.Name.Equiv m x.name := fun h => hne (eqv_trans' h hn)
  refine {
    type_dname := by rw [ht]; exact hy39,
    rclass_eq := hc, at_or_below := hmx, ne_name := hnx,
    rdata_eq := rdata_fields (by rw [hd, hyt]; rfl),
    sub_yxdomain := ?_ }
  rw [dnameSubstitute_below hmy hne] at hsub
  rw [dnameSubstitute_below hmx hnx, DnsResponderLookupNegative.equiv_length hn]
  exact hsub

theorem done_dname (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn])
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {s' rp'}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len = ok (.Ok .Done, s', rp'))
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  obtain ⟨hj0, y0, _hdas⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hW.named.1 hx d hda
  have hd_lt := _hdas.in_records; have hrr0 := _hdas.rr_eq; have hzz := _hdas.zone_eq; have hkk := _hdas.kind_dname
  have hmy0 := _hdas.at_or_below; have hne0 := _hdas.ne_name
  obtain ⟨hil, y, t, _hda⟩ := dname_ainv MI hlaw (hW.head MI) d at_ len hd_lt
    (fun hj => hkk) m hW.named.1 hW.named.2.1 hW.named.2.2 hdn
  have hyr := _hda.rr_eq; have hyt := _hda.rdata_eq; have htv := _hda.target_valid; have hy39 := _hda.type_dname
  have hdone := _hda.on_done
  have e : y0 = y := by
    have : (recordRows MI s)[d.val]'hj0 = (recordRows MI s)[d.val]'hil := rfl
    rw [this, hyr, Option.some.injEq] at hrr0; exact hrr0.symm
  subst e
  obtain ⟨A1, hDd⟩ := hdone rfl
  have hA1 := hDd.answer
  have outcome := hDd.out
  have hym : y0 ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
    (DnsResponderStore.mem_zoneRRs MI s z.val y0).mpr ⟨d.val, hj0, by rw [hzz], hrr0⟩
  have hyc := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl y0 hym
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hycl : y0.rclass = qn.qclass := hyc.1.trans (Fin.ext (by rw [hzc, hW.qclass]))
  have hcopy : ∃ x ∈ A1, Dns.SameRR x y0 := by
    rcases hA1 with ⟨rfl, x, hx, hxs⟩ | rfl
    · exact ⟨x, hx, hxs⟩
    · exact ⟨y0, by simp, DnsResponderStore.sameRR_refl y0⟩
  have hsub : ∀ x ∈ A1, x ∈ A ∨ x = y0 := by
    intro x hx
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact Or.inl hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_singleton.mp hx)
  have hAA1 : ∀ x ∈ A, x ∈ A1 := by
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact fun _ => id
    · exact fun _ => List.mem_append_left _
  have last : NoAlias A1 m := by
    intro x hx type
    rcases hsub x hx with hx | rfl
    · exact hW.fresh MI hlaw hnl x hx type
    · rw [hy39] at type; cases type
  have htold : ∀ x ∈ A1, Told Zs q qn A1 x := by
    intro x hx
    rcases hsub x hx with hx | rfl
    · exact (hW.told x hx).mono hAA1
    · exact hW.toldHere MI hq hzl hzc hcont hncut hAA1 (.dname hym hy39 hmy0 hne0)
  obtain ⟨x2, hx2, hx2s⟩ := hcopy
  rcases outcome with hL | hS
  · have hI1 := hL.inv; have hrc1 := hL.rcode; have haa1 := hL.aa; have hlong := hL.too_long
    obtain ⟨L, hR14⟩ := (hI1).rows; have hB := hR14.built; have hLA := hR14.an
    have hsubyx : m.dnameSubstitute y0.name t = .yxdomain := by
      rw [dnameSubstitute_below hmy0 hne0]
      have : ¬ Dns.Name.wireLength (m.take (m.length - y0.name.length) ++ t) ≤ 255 := by
        rw [← DnsResponderStore.flat_length]; omega
      simp [this]
    have _hyx := yx_witness hx2s hyt hy39 hmy0 hne0 hsubyx
    have w1 := _hyx.type_dname; have w2 := _hyx.rclass_eq; have w3 := _hyx.at_or_below
    have w4 := _hyx.ne_name; have w5 := _hyx.rdata_eq; have w6 := _hyx.sub_yxdomain
    refine walk_close MI hW L hB (by rw [hLA]; exact hAA1) ?_ (by rw [hLA]; exact htold) ?_
      (.tooLong hrc1 (by rw [hLA]; exact last)
        ⟨_, hW.zones ▸ zoneOf_mem MI s z.val hzl, Fin.ext (by rw [hzc, hW.qclass]), y0, hym, hy39, hmy0, hne0, t, hyt, hsubyx⟩
        ⟨x2, by rw [hLA]; exact hx2, w1, w2.trans hycl, w3, w4, t, w5, w6⟩)
      (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI)
      (fun _ _ _ _ _ => hncut.rules)
    · intro full hfa hfr hfaa zd hin
      have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
      subst e
      obtain ⟨hn0, hn1⟩ := yx_not full rp'.rcode hfr hrc1
      refine {
        exists_not_denied := fun he => absurd he hnex
        cname_copied := fun _ _ _ r mem rclass owner _ _ =>
          absurd ⟨r, mem, rclass, (DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl r mem).2, below_of_eqv owner⟩ hnex
        noerror_selected := fun h => absurd h hn0
        beside_no_cname := fun h => by rcases h with h | h <;> contradiction
        dname_part := ?_
      }
      intro _ d' hd' _ hdt _ hmb _ target htg
      have e := dname_unique (zone_rules MI hg z.val hzl).dname_rules hym hd' hy39 hdt hmy0 hmb
      subst e
      rw [hyt] at htg
      simp only [Dns.RData.fields.injEq, List.cons.injEq, and_true, true_and] at htg
      subst htg
      refine ⟨fun _ => {
        rcode := by rw [hfr, hrc1, yxdomain_val]; rfl, aa := by rw [hfaa, haa1]; exact hW.aaT MI,
        dname_in := ⟨x2, by rw [hfa, hLA]; exact hx2, hx2s⟩ }, fun n' hn' => by rw [hsubyx] at hn'; cases hn'⟩
    · rw [hLA]
      intro h5 h255 x hx hxc hx5 t' ht'
      rcases hsub x hx with hx | rfl
      · exact hW.targets h5 h255 x hx hxc hx5 t' ht'
      · rw [hy39] at hx5; cases hx5

  · have stopType := hS.kind; have headSame := hS.head; have valid := hS.valid; have answerInv := hS.inv
    obtain ⟨L, hR15⟩ := (answerInv).rows; have hB := hR15.built; have hLA := hR15.an
    have hrc1 := headSame.1.trans hW.rcode
    have hsubstitute : m.dnameSubstitute y0.name t = .redirected (m.take (m.length - y0.name.length) ++ t) := by
      rw [dnameSubstitute_below hmy0 hne0]
      simp [valid.2]
    have hstop : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → False := by
      intro notCname notAny
      rcases stopType with stop | stop
      · exact notCname (by
          rw [← hW.qtype]
          rw [show rp.qtype = responder.store.CNAME from stop, CNAME_val]
          rfl)
      · exact notAny (by
          rw [← hW.qtype]
          rw [show rp.qtype = responder.resolve.ANY from stop, DnsResponderLookupNegative.ANY_val]
          rfl)
    have cnameType := synthCname_type m y0 t
    have hmade := synthCname_made hy39 hyt hmy0 hne0 valid
    refine walk_close MI hW L hB (by rw [hLA]; exact fun x hx => List.mem_append_left _ (hAA1 x hx)) ?_ ?_ ?_
      (.noError hrc1 fun h5 h255 => (hstop h5 h255).elim)
      (fun _ => by rw [headSame.2.1]; exact hW.aaT MI)
      (fun _ _ => by rw [headSame.2.1]; exact hW.aaT MI)
      (fun _ _ _ _ _ => hncut.rules)
    · intro full hfa hfr hfaa zd hin
      have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
      subst e
      have noRecord : ∀ r ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2,
          ¬ Dns.Name.Equiv r.name m := by
        intro r member eqName
        have facts := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl r member
        exact hnex (DnsResponderSpec.nameExists_iff.mpr ⟨r,
          { mem := member, rclass := facts.1, in_zone := facts.2, below := below_of_eqv eqName }⟩)
      refine {
        exists_not_denied := fun he => absurd he hnex
        cname_copied := fun _ _ _ r member _ eqName _ _ => absurd eqName (noRecord r member)
        noerror_selected := fun _ _ r member _ eqName _ => absurd eqName (noRecord r member)
        beside_no_cname := fun _ ⟨_, r, member, ⟨_, eqName, _⟩⟩ => absurd eqName (noRecord r member)
        dname_part := ?_
      }
      intro _ d' hd' _ hdt _ hmb _ target htg
      have e := dname_unique (zone_rules MI hg z.val hzl).dname_rules hym hd' hy39 hdt hmy0 hmb
      subst d'
      rw [hyt] at htg
      simp only [Dns.RData.fields.injEq, List.cons.injEq, and_true, true_and] at htg
      subst target
      constructor
      · intro overflow
        rw [hsubstitute] at overflow
        cases overflow
      intro n' redirects
      rw [hsubstitute] at redirects
      cases redirects
      refine {
        rcode := Or.inl ?_, aa := ?_, dname_in := ⟨x2, ?_, hx2s⟩,
        synth := ⟨synthCname m y0 t, { mem := ?_, owner := eqv_refl _, synth := ?_, ttl := rfl }⟩ }
      · rw [hfr, hrc1, noerror_val]
        rfl
      · rw [hfaa, headSame.2.1]
        exact hW.aaT MI
      · rw [hfa, hLA]
        exact List.mem_append_left _ hx2
      · rw [hfa, hLA]
        simp
      · exact hmade
    · rw [hLA]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (htold x hx).mono fun _ => List.mem_append_left _
      · rw [List.mem_singleton] at hx
        subst hx
        exact hW.toldHere MI hq hzl hzc hcont hncut (fun x hx => List.mem_append_left _ (hAA1 x hx)) (.synthesized hym hmade (eqv_refl _) rfl)
    · intro notCname notAny
      rcases stopType with stop | stop
      · exact False.elim (notCname (by
          rw [← hW.qtype]
          rw [show rp.qtype = responder.store.CNAME from stop, CNAME_val]
          rfl))
      · exact False.elim (notAny (by
          rw [← hW.qtype]
          rw [show rp.qtype = responder.resolve.ANY from stop, DnsResponderLookupNegative.ANY_val]
          rfl))

theorem done_absent (hlaw : DnsResponderArena.MemoryLawful MI) (hq : q.question = [qn])
    (hW : WalkInv MI config held Zs q qn V A m first s rp at_ len) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok none) (ask : responder.Ask) {s' rp'}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok .Done, s', rp')) (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) :
    WalkOut MI Zs q qn V [m] first s' rp' := by
  have hncut := nc_cutnone MI hlaw hW hst hzone hz ho
  have hg := hW.ainv.good
  obtain ⟨rest, hx⟩ := drop_of_at (hW.named.2.2 st hst)
  obtain ⟨rfl, hzl, hzc, hcont⟩ := inzone MI hlaw hg hst at_ rp.qclass rp.qtype m rest hW.named.1 hx hzone hz ho
  have hzlen : z.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
  have hnex := not_exists_of MI hlaw hg z hzl st at_ m rest hW.named.1 hx hb3
  have hrules := absent_rules MI hlaw hg z hzl st at_ m rest hW.named.1 hx hnex hda
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg) (name_in MI hlaw hW.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hW.head MI) hW.rcode z hzlen at_ len m hW.named ask habs
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hcl : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1 = qn.qclass := Fin.ext (by rw [hzc, hW.qclass])
  -- the NXDOMAIN ends
  have hnxd : DnsResponderLookupAbsent.NxOut MI config held A (first || rp.aa) (.Ok .Done) s' rp' →
      WalkOut MI Zs q qn V [m] first s' rp' := by
    intro hnx
    obtain ⟨hI1, hrc1, haa1⟩ := hnx.1 rfl
    obtain ⟨L, hR16⟩ := (hI1).rows; have hB := hR16.built; have hLA := hR16.an
    refine walk_close MI hW L hB (fun x hx => by rw [hLA]; exact hx) ?_ (by rw [hLA]; exact hW.told)
      (by rw [hLA]; exact hW.targets)
        (.missing hrc1 (by rw [hLA]; exact hW.fresh MI hlaw hnl) (.inl ⟨_, hW.zones ▸ zoneOf_mem MI s z.val hzl, hcl, hcont, hnex⟩))
        (fun hf => by rw [haa1]; exact hW.aaT MI)
      (fun _ _ => by rw [haa1]; exact hW.aaT MI) (fun _ _ _ _ _ => hncut.rules)
    intro full _ _ _ zd hin
    have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
    subst e
    exact hrules full qn
  rcases DnsResponderLookupAbsent.absentOut_source MI hg z hzl hcont hnex hout with ⟨src, hcov, wanted, cn, hans, -, hwc⟩ | ⟨-, hnx⟩
  · obtain ⟨L, hB, _, hrc1, haa1, ⟨N, hN, hNs⟩, -, hno5⟩ := hwc.1 rfl
    have hkeep : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any →
        ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → x ∈ A := by
      intro h5 h255 x hx hx5
      rw [hN] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hx
      · obtain ⟨j, y, hat, rfl⟩ := hNs x hx
        exact absurd hx5 (hno5 (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255) j y hat)
    refine walk_close MI hW L hB (fun x hx => by rw [hN]; exact List.mem_append_left _ hx) ?_ ?_ ?_
      (.noError hrc1 (hW.noLoop MI hlaw hnl hkeep)) (fun hf => by rw [haa1]; exact hW.aaT MI) (fun _ _ => by rw [haa1]; exact hW.aaT MI)
      (fun _ _ _ _ _ => hncut.rules)
    · intro full _ _ _ zd hin
      have e := inz_eq MI hg hW.zones z.val hzl (by rw [hzc, hW.qclass]) hcont hin
      subst e
      exact hrules full qn
    · rw [hN]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hW.told x hx).mono fun _ => List.mem_append_left _
      · obtain ⟨j, y, hat, rfl⟩ := hNs x hx
        have hat := DnsResponderLookupNegative.AtSrc.keeps' hmv.keeps hat
        exact hW.toldHere MI hq hzl hzc hcont hncut (fun _ => List.mem_append_left _) (.wildcard hat.mem_zone hcov hat.owner (eqv_refl _) rfl
          (hat.sel.imp (fun h => hW.qtype ▸ AnsweredSpec.sel_imp (hans _ rfl) h) And.left))
    · rw [hN]
      intro h5 h255 x hx hxc hx5 t ht
      rcases List.mem_append.mp hx with hx | hx
      · exact hW.targets h5 h255 x hx hxc hx5 t ht
      · obtain ⟨j, y, hat, rfl⟩ := hNs x hx
        exact absurd hx5 (hno5 (by rw [hW.qtype]; exact h5) (by rw [hW.qtype]; exact h255) j y hat)
  · exact hnxd hnx

end Done2

end DnsResponderLookupChain

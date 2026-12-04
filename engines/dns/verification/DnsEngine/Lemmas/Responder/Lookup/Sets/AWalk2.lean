import DnsEngine.Lemmas.Responder.Lookup.Sets.RWalk
import DnsEngine.Lemmas.Responder.Lookup.Sets.AWalk1
import DnsEngine.Lemmas.Responder.Lookup.Chain.Next
import DnsEngine.Lemmas.Responder.Lookup.Misc.Sections

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupSets
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

section AWalk

theorem noTarget_of {x : Dns.RR} {k : Nat} (h : x.type.val = k)
    (hk : k ∉ [2, 3, 4, 7, 15, 33]) : NoTarget x := by
  exact {
    ne_ns := fun he => hk (by simp [← h, he]),
    ne_md := fun he => hk (by simp [← h, he]),
    ne_mf := fun he => hk (by simp [← h, he]),
    ne_mb := fun he => hk (by simp [← h, he]),
    ne_mx := fun he => hk (by simp [← h, he]),
    ne_srv := fun he => hk (by simp [← h, he]) }

/-- Every answer and authority RR with an additional section target has the
target's addresses in the reply (`Dns.AdditionalAddresses` of `L`). -/
def Addrs (held : List Dns.RR) (L : Secs) : Prop :=
  ∀ x ∈ L.an ++ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) → AddrAt held L x nm six

/-- `Addrs` of whatever RRs the rows of `rp'` stand for. -/
def AOut (MI : responder.Memory M Z R B O S X) (held : List Dns.RR) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∀ L, Built MI s' rp' L → Addrs held L

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
  {qn : Dns.Question}

/-- A reply with nothing past an answer section of `NoTarget` RRs. -/
theorem aout_ainv {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A s rp) (hA : NT A) : AOut MI held s rp := by
  intro L hb x hx nm six hat
  have _hs22 := hI; obtain ⟨L0, hb0, _, _hr23⟩ := _hs22.rows; obtain ⟨ho0, ha0⟩ := _hr23
  obtain ⟨hn0, -, -⟩ := ho0
  have e := DnsResponderLookupNegative.built_unique hb0 hb
  subst e
  have hx' := hx
  rw [hn0, List.append_nil, ha0] at hx'
  rw [built_target hb0 hx (hA x hx')] at hat
  cases hat

/-- The end of a name's scan (`ADone`) with the answer RRSets whole (`ROut`)
gives `Addrs`: after `additional`, the answer's targets have their addresses
(`additional_addrs`); after `negative`, no answer or authority RR has a
target. -/
theorem aout_of_adone (hlaw : DnsResponderArena.MemoryLawful MI) {A0 : List Dns.RR}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} (hA0 : NT A0)
    (hD : ADone MI config held A0 s' rp') (hR : ROut MI held qn s' rp') : AOut MI held s' rp' := by
  rcases hD with ⟨s1, rp1, hI1, hadd⟩ | hneg
  · have hI1' := hI1
    have _hs21 := hI1; have hg := _hs21.good; have hd := _hs21.data
    obtain ⟨L1, hb1, hf1, ho1⟩ := _hs21.rows
    have hA1 : DnsResponderLookupNegative.AInv MI config held .Answer L1.an s1 rp1 := {
      good := hg,
      data := hd,
      rows := ⟨L1, hb1, hf1, ⟨ho1, rfl⟩⟩ }
    obtain ⟨hn1, -, -⟩ := ho1
    obtain ⟨Lf, hbf, hrcf⟩ := hR
    have hkf := additional_keeps MI hlaw hI1' hadd rfl L1 hb1 Lf hbf
    have hRC : RC held (SigQ qn) L1.an := by rw [← hkf.1]; exact hrcf
    have H := additional_addrs MI hlaw hA1 hRC hadd rfl
    intro L hb x hx nm six hat
    have hk := additional_keeps MI hlaw hI1' hadd rfl L1 hb1 L hb
    rw [hk.2, hn1, List.append_nil, hk.1] at hx
    exact H L hb x hx nm six hat
  · intro L hb x hx nm six hat
    obtain ⟨han, hns, -⟩ := hneg L hb
    have hn : NoTarget x := by
      rcases List.mem_append.mp hx with hx' | hx'
      · rw [han] at hx'; exact hA0 x hx'
      · exact noTarget_of (hns x hx') (by decide)
    rw [built_target hb hx hn] at hat
    cases hat

theorem nt_node (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {z : Usize} (hzlen : z.val < s.zones_len.val)
    {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
  obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  obtain ⟨_, _, _, _hr18⟩ := hnext a l rfl; obtain ⟨_, c, _, _hr19⟩ := _hr18
  obtain ⟨y, hyr, _, _hr20⟩ := _hr19; obtain ⟨hck, -, hI1, -⟩ := _hr20
  have hy5 : y.type.val = Dns.RRType.cname := by rw [(rrOf_fields hyr).1, fin16_val, hck, CNAME_val]; rfl
  refine ⟨A ++ [y], hI1, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hA x hx
  · rw [List.mem_singleton] at hx; subst hx; exact noTarget_of hy5 (by decide)

theorem nt_dname (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {st : Slice U8} {best z d : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hda : responder.store.Server.dname_above MI s z st at_ = ok (some d)) {r s1 rp1}
    (hdn : responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len = ok (r, s1, rp1)) :
    (∀ a l, r = .Ok (.Next a l) → ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1) ∧
    (r = .Ok .Done → AOut MI held s1 rp1) := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, _hr17⟩ := rzone MI hlaw hR hst hzone hz ho; obtain ⟨hzlen, hcont⟩ := _hr17
  obtain ⟨hj0, y0, _hdas⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg z st
    at_ m rest hR.named.1 hx d hda
  have hd_lt := _hdas.in_records; have hrr0 := _hdas.rr_eq; have hzz := _hdas.zone_eq; have hkk := _hdas.kind_dname
  obtain ⟨hil, y, t, _hda⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first) d at_
    len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
  have hyr := _hda.rr_eq; have hy39 := _hda.type_dname; have hdone := _hda.on_done; have hnext := _hda.on_next
  have hS : (DnsResponderLookupExact.synthCname m y t).type.val = 5 := by
    simp [DnsResponderLookupExact.synthCname, fin16_val, CNAME_val]
  have hNA : ∀ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) → NT A1 := by
    intro A1 hA1 x hx
    rcases hA1 with ⟨rfl, -⟩ | rfl
    · exact hA x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hA x hx
      · rw [List.mem_singleton] at hx; subst hx; exact noTarget_of hy39 (by decide)
  have hNS : ∀ A1, NT A1 → NT (A1 ++ [DnsResponderLookupExact.synthCname m y t]) := by
    intro A1 hN x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hN x hx
    · rw [List.mem_singleton] at hx; subst hx; exact noTarget_of hS (by decide)
  refine ⟨fun a l hr => ?_, fun hr => ?_⟩
  · obtain ⟨A1, hA1, _, _hr15⟩ := hnext a l hr; obtain ⟨_, _, _, _hr16⟩ := _hr15
    obtain ⟨-, hI1, -⟩ := _hr16
    exact ⟨_, hI1, hNS A1 (hNA A1 hA1)⟩
  · obtain ⟨A1, hA1, hc⟩ := hdone hr
    rcases hc with ⟨hI1, -⟩ | ⟨-, -, -, ⟨-, hI1⟩⟩
    · exact aout_ainv MI hI1 (hNA A1 hA1)
    · exact aout_ainv MI hI1 (hNS A1 (hNA A1 hA1))

theorem nt_absent (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (hb3 : responder.store.Server.name_exists MI s z st at_ = ok false) (ask : responder.Ask) {a l : Usize} {s1 rp1}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
  have hg := hR.ainv.good
  obtain ⟨rest, hx, hzl, _hr14⟩ := rzone MI hlaw hR hst hzone hz ho; obtain ⟨hzlen, hcont⟩ := _hr14
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hR.head first) hR.rcode z hzlen at_ len m hR.named
    ask habs
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hwild : ∀ src cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype cn src m A (first || rp.aa)
      (.Ok (.Next a l)) s1 rp1 → ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
    intro src cn hw
    obtain ⟨t, L, _, _hr10⟩ := hw.2 a l rfl; obtain ⟨hinv, hB, _, _hr11⟩ := _hr10
    obtain ⟨_, ⟨N, hN, hNs⟩, _, _hr12⟩ := _hr11; obtain ⟨_, _, j, _hr13⟩ := _hr12
    obtain ⟨y, hat, hy5, -⟩ := _hr13
    have hsrc : ∀ j y, DnsResponderLookupNegative.AtSrc MI s1 z rp.qtype cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv y.name src := by
      intro j y hat
      obtain ⟨hj, hy, hyz, _hr9⟩ := DnsResponderLookupNegative.AtSrc.keeps' hmv.keeps hat
      obtain ⟨hys, -⟩ := _hr9
      exact ⟨(DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩, hys⟩
    obtain ⟨hyM, hys⟩ := hsrc j y hat
    have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer L.an s1 rp1 := by
      have _hs8 := hinv; have hg' := _hs8.good; have hd' := _hs8.data
      obtain ⟨L0, hB0, hf0, ho0⟩ := _hs8.rows
      exact {
        good := hg',
        data := hd',
        rows := ⟨L0, hB0, hf0, ⟨ho0, by rw [DnsResponderLookupNegative.built_unique hB0 hB]⟩⟩ }
    refine ⟨L.an, hI1, fun x hx => ?_⟩
    rw [hN] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
      obtain ⟨hyM', hys'⟩ := hsrc j' y' hat'
      have hce := (DnsResponderLookupChain.zone_rules MI hg z.val hzl).cname_exclusive y hyM hy5 y' hyM'
        (DnsResponderLookupChain.eqv_trans' hys' (eqv_symm hys)) ((hf y' hyM').1.trans (hf y hyM).1.symm)
      rcases hce with h | h | h | h | h | ⟨h, -⟩ <;> exact noTarget_of h (by decide)
  rcases hout with ⟨k, -, -, ⟨-, -, hw, hn⟩⟩ | ⟨-, hn⟩
  · exact (Classical.em _).elim (fun ho' => (hw ho').elim fun cn h => hwild _ cn h.2) (fun ho' => absurd rfl ((hn ho').2 a l))
  · exact absurd rfl (hn.2 a l)

theorem nt_next (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {a l : Usize} {s1 rp1}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
  have hg := hR.ainv.good
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h (.Next a l) rfl
  cases hon with
  | dsNode _ hst hzone hz ho hb hqd hn =>
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    exact nt_node MI hlaw hR hA (by rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl) hn
  | node _ hst hzone hz ho _ hn =>
    obtain ⟨_, _, hzl, _hr7⟩ := rzone MI hlaw hR hst hzone hz ho; obtain ⟨hzlen, -⟩ := _hr7
    exact nt_node MI hlaw hR hA hzlen hn
  | dname _ hst hzone hz ho _ hb3 hda hn => exact (nt_dname MI hlaw hR hA hst hzone hz ho hda hn).1 a l rfl
  | absent _ hst hzone hz ho _ hb3 hda hn => exact nt_absent MI hlaw hR hA hst hzone hz ho hb3 ask hn

theorem awalk_done (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    AOut MI held s' rp' := by
  have hO := rwalk_done MI hlaw q hq ask hR h
  have hg := hR.ainv.good
  have hnI : NameIn MI s { rp with aa := first || rp.aa } at_ len :=
    hR.named.nameIn.head rp.rcode (first || rp.aa) rp.blocked
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol => exact aout_ainv MI (hR.ainv.head responder.write.SERVFAIL rp.aa rp.blocked) hA
  | outsideFirst hf hst hzone hout =>
    obtain ⟨hs1, st', bl, _hr6⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
    obtain ⟨-, -, hrp⟩ := _hr6
    rw [hs1, hrp]
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact aout_ainv MI (hR.ainv.head responder.write.REFUSED rp.aa rp.blocked) hA
    · simp only [↓reduceIte]
      exact aout_ainv MI (hR.ainv.head responder.write.NXDOMAIN rp.aa true) hA
  | outsideLater hf _ hst hzone => exact aout_ainv MI hR.ainv hA
  | referral _ hst hzone hz ho hb hnds href =>
    obtain ⟨-, -, -, hI'⟩ := DnsResponderLookupNegative.referral_ainv MI hlaw hR.ainv (by simp [rank]) _ _ href
    have hI' := hI' rfl
    have hN := referral_addrs MI hlaw hR.ainv hR.rc (by simp [rank]) _ _ href rfl
    intro L hbL x hx nm six hat
    rcases List.mem_append.mp hx with hx' | hx'
    · have _hs4 := hI'; obtain ⟨L0, hb0, _, _hr5⟩ := _hs4.rows; obtain ⟨-, ha0⟩ := _hr5
      rw [← DnsResponderLookupNegative.built_unique hb0 hbL, ha0] at hx'
      rw [built_target hbL hx (hA x hx')] at hat
      cases hat
    · exact hN L hbL x hx' nm six hat
  | dsNode hfr hst hzone hz ho hb hqd hn =>
    rename_i st best z cut
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    have hzlen : z.val < s.zones_len.val := by
      rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
    exact aout_of_adone MI hlaw hA (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl) hO
  | node _ hst hzone hz ho hb2 hn =>
    obtain ⟨_, _, hzl, _hr3⟩ := rzone MI hlaw hR hst hzone hz ho; obtain ⟨hzlen, -⟩ := _hr3
    exact aout_of_adone MI hlaw hA (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl) hO
  | ent _ hst hzone hz ho hb2 hb3 hneg =>
    obtain ⟨_, _, hzl, _hr2⟩ := rzone MI hlaw hR hst hzone hz ho; obtain ⟨hzlen, -⟩ := _hr2
    exact aout_of_adone MI hlaw (config := config) hA (Or.inr (neg_end MI hlaw (hR.head first) _ hzlen _ hneg)) hO
  | dname _ hst hzone hz ho _ hb3 hda hn => exact (nt_dname MI hlaw hR hA hst hzone hz ho hda hn).2 rfl
  | absent _ hst hzone hz ho _ hb3 hda hn =>
    obtain ⟨_, _, hzl, _hr1⟩ := rzone MI hlaw hR hst hzone hz ho; obtain ⟨hzlen, -⟩ := _hr1
    exact aout_of_adone MI hlaw hA (absent_adone MI hlaw (hR.head first) _ at_ len hzlen hnI ask hn rfl) hO

/-- The walk of `Server::follow`, name by name (`Follows`), ends with every
answer and authority RR's target's addresses in the reply. -/
theorem awalk (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ A m, RInv MI config held qn A m s rp at_ len → NT A → AOut MI held s' rp' := by
  induction hf with
  | done h => intro A m hR hA; exact awalk_done MI hlaw q hq ask hR hA h
  | next h1 _ ih =>
    intro A m hR hA
    obtain ⟨A1, t, hR1⟩ := rwalk_next MI hlaw q hq ask hR h1
    obtain ⟨A2, hI2, hN2⟩ := nt_next MI hlaw q hq ask hR hA h1
    exact ih A1 t hR1 (by rw [ainv_eq hR1.ainv hI2]; exact hN2)

end AWalk

/-- RFC 1035 3.3 and RFC 3596 3 for every complete answer of the zone lookup
(`DoneGroups.addrs`): for each NS, MD, MF, MB, MX and SRV RR in the answer
or authority section, every A RR (and for NS, MX and SRV every AAAA RR) held
for its target in its CLASS is in the answer or additional section. -/
theorem done_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
      DnsResponderLookupContent.DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      ∀ addresses, Dns.AdditionalAddresses ((respOf config addresses).withData (dataOf MI s)).held
        (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L) := by
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc addresses
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  have hq1 := hc.question_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq; have hB := hc.built
  have hR : RInv MI config (dataOf MI (DnsResponderLookup.staged0 s t)).held q [] q.qname (DnsResponderLookup.staged0 s t)
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked) 0#usize
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len :=
    { ainv := I0, named := hn0, rcode := hrc0, qtype := hkind, qclass := hclass, rc := rc_nil _ _ }
  have H := awalk MI hlaw m hq1 ask hF [] q.qname hR (fun x hx => by cases hx)
  have hheld : ((respOf config addresses).withData (dataOf MI s)).held =
      (dataOf MI (DnsResponderLookup.staged0 s t)).held := rfl
  rw [hheld]
  intro r hr n six ht a ha hn hcl hty
  obtain ⟨y, hy, hya⟩ := H L hB r hr n six ht a ha hn hcl hty
  refine ⟨y, ?_, hya⟩
  have hadd : (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).additionalRRs = L.gl ++ L.ex :=
    DnsResponderTrunc.reply_additionalRRs _ _ _ _ _ _
  rw [hadd]
  show y ∈ L.an ++ (L.gl ++ L.ex)
  rw [← List.append_assoc]
  exact hy

/-! ## No two copies of one RR in the reply (RFC 2181 5): from its sections -/

/-- The reply holds no two copies of one RR when each section holds none and
RRs of different sections are of different RRSets. -/
theorem noDup_of_parts {an ns gl ex : List Dns.RR}
    (han : an.Pairwise (fun a b => ¬ Dns.SameRR a b)) (hns : ns.Pairwise (fun a b => ¬ Dns.SameRR a b))
    (hgl : gl.Pairwise (fun a b => ¬ Dns.SameRR a b)) (hex : ex.Pairwise (fun a b => ¬ Dns.SameRR a b))
    (hA : ∀ a ∈ an, ∀ b ∈ ns ++ (gl ++ ex), ¬ Dns.SameRRSet a b)
    (hN : ∀ a ∈ ns, ∀ b ∈ gl ++ ex, ¬ Dns.SameRRSet a b)
    (hE : ∀ r ∈ ex, ∀ x ∈ an ++ ns ++ gl, ¬ Dns.SameRRSet x r) :
    (an ++ ns ++ (gl ++ ex)).Pairwise (fun a b => ¬ Dns.SameRR a b) := by
  have nr : ∀ a b, ¬ Dns.SameRRSet a b → ¬ Dns.SameRR a b := fun a b h h' => h h'.1
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨han, hns, fun a ha b hb =>
    nr _ _ (hA a ha b (List.mem_append_left _ hb))⟩, List.pairwise_append.mpr ⟨hgl, hex, fun a ha b hb =>
    nr _ _ (hE b hb a (List.mem_append_right _ ha))⟩, fun a ha b hb => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact nr _ _ (hA a ha b (List.mem_append_right _ hb))
  · exact nr _ _ (hN a ha b hb)

/-- `DoneGroups.noDup` (RFC 2181 5) of a complete answer from: no two copies
of one RR within the answer, authority, glue and other address sections,
and no answer RR of an authority RR's RRSet (the premise of
`DnsResponderLookupMisc.done_answerSep_of`); the other sections are apart by
`done_answerSep_of`, `done_authoritySep` and `done_extraSep`. -/
theorem done_noDup_of (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DnsResponderLookupContent.DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L)
    (han : L.an.Pairwise (fun a b => ¬ Dns.SameRR a b)) (hns : L.ns.Pairwise (fun a b => ¬ Dns.SameRR a b))
    (hgl : L.gl.Pairwise (fun a b => ¬ Dns.SameRR a b)) (hex : L.ex.Pairwise (fun a b => ¬ Dns.SameRR a b))
    (hans : ∀ a ∈ L.an, ∀ b ∈ L.ns, ¬ Dns.SameRRSet a b) :
    (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).records.Pairwise
      (fun a b => ¬ Dns.SameRR a b) := by
  have hadd : (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).additionalRRs = L.gl ++ L.ex :=
    DnsResponderTrunc.reply_additionalRRs _ _ _ _ _ _
  rw [DnsResponderLookupDone.fullOf, DnsResponderTrunc.reply_records]
  exact noDup_of_parts han hns hgl hex
    (fun a ha b hb => DnsResponderLookupMisc.done_answerSep_of MI hlaw hc hans a ha b (by rw [hadd]; exact hb))
    (fun a ha b hb => DnsResponderLookupMisc.done_authoritySep MI hlaw hc a ha b (by rw [hadd]; exact hb))
    (DnsResponderLookupMisc.done_extraSep MI hlaw hc)

end DnsResponderLookupSets

#print axioms DnsResponderLookupSets.other_zone_at
#print axioms DnsResponderLookupSets.rc_node
#print axioms DnsResponderLookupSets.rc_cname
#print axioms DnsResponderLookupSets.rc_dname_row
#print axioms DnsResponderLookupSets.none_at
#print axioms DnsResponderLookupSets.rc_none
#print axioms DnsResponderLookupSets.rrset_in_reply_true
#print axioms DnsResponderLookupSets.record_in_reply_true
#print axioms DnsResponderLookupSets.addresses_of_loop_addrs
#print axioms DnsResponderLookupSets.target_spec
#print axioms DnsResponderLookupSets.addresses_loop_addrs
#print axioms DnsResponderLookupSets.additional_addrs
#print axioms DnsResponderLookupSets.referral_tail_addrs
#print axioms DnsResponderLookupSets.same_data_false
#print axioms DnsResponderLookupSets.same_as_row_false
#print axioms DnsResponderLookupSets.record_in_reply_false
#print axioms DnsResponderLookupSets.rwalk
#print axioms DnsResponderLookupSets.done_rrsets
#print axioms DnsResponderLookupSets.awalk
#print axioms DnsResponderLookupSets.done_addrs
#print axioms DnsResponderLookupSets.done_noDup_of

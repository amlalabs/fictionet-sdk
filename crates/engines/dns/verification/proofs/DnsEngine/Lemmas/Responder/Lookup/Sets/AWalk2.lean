import DnsEngine.Lemmas.Responder.Lookup.Sets.RWalk
import DnsEngine.Lemmas.Responder.Lookup.Sets.AWalk1
import DnsEngine.Lemmas.Responder.Lookup.Chain.Next
import DnsEngine.Lemmas.Responder.Lookup.Misc.Sections

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupSets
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

/-- The additional section of `L`, for data that the server may use: every
answer and authority RR with an additional section target has the target's
addresses in the reply (`Dns.AdditionalAddresses`), and no other RR is
there (`OnlyAddresses`). -/
structure Addrs (use : Dns.RR → Prop) (held : List Dns.RR) (L : Secs) : Prop where
  targets : ∀ x ∈ L.an ++ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) → AddrAt use L x nm six
  added : OnlyAddresses use held L

/-- `Addrs` of whatever RRs the rows of `rp'` stand for. -/
def AOut (MI : responder.Memory M Z R B O S X) (held : List Dns.RR) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∀ L, Built MI s' rp' L → Addrs (UsableNow MI s') held L

/-- Nothing in the additional section, and no RR with a target. -/
theorem addrs_none {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {use : Dns.RR → Prop} {held : List Dns.RR} {L : Secs} (hb : Built MI s rp L)
    (hn : ∀ x ∈ L.an ++ L.ns, NoTarget x) (hg : L.gl = []) (he : L.ex = []) : Addrs use held L where
  targets := fun x hx nm six hat => by rw [built_target hb hx (hn x hx)] at hat; cases hat
  added := by simp [OnlyAddresses, hg, he]

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
  {qn : Dns.Question}

/-- A reply with nothing past an answer section of `NoTarget` RRs. -/
theorem aout_ainv {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A s rp) (hA : NT A) : AOut MI held s rp := by
  intro L hb
  obtain ⟨hn0, hg0, he0⟩ := hI.toInv.open_ hb
  exact addrs_none hb (by rw [hn0, List.append_nil, hI.an_eq hb]; exact hA) hg0 he0

/-- The end of a name's scan (`ADone`) with the answer RRSets whole (`ROut`)
gives `Addrs`: after `additional`, the answer's targets have their addresses
(`additional_addrs`); after `negative`, no answer or authority RR has a
target. -/
theorem aout_of_adone (hlaw : DnsResponderArena.MemoryLawful MI) {A0 : List Dns.RR}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} (hA0 : NT A0)
    (hD : ADone MI config held A0 s' rp') (hR : ROut MI held qn s' rp') : AOut MI held s' rp' := by
  match hD with
  | .additional (s1 := s1) (rp1 := rp1) (inv := hI1) (addl := hadd) =>
    have hI1' := hI1
    obtain ⟨L1, hb1⟩ := hI1.built
    have hA1 : DnsResponderLookupNegative.AInv MI config held .Answer L1.an s1 rp1 :=
      DnsResponderLookupNegative.AInv.ofInv hI1 (fun L hb => by rw [DnsResponderLookupNegative.built_unique hb hb1])
    have ho1 := hI1.open_ hb1
    obtain ⟨hn1, -, -⟩ := ho1
    obtain ⟨Lf, hbf, hrcf⟩ := hR
    have hkf := additional_keeps MI hlaw hI1' hadd rfl L1 hb1 Lf hbf
    have hRC : RC held (SigQ qn) L1.an := by rw [← hkf.1]; exact hrcf
    intro L hb
    obtain ⟨targets, added⟩ := additional_addrs MI hlaw hA1 hRC hadd L hb
    have hk := additional_keeps MI hlaw hI1' hadd rfl L1 hb1 L hb
    exact ⟨by rw [hk.2, hn1, List.append_nil, hk.1]; exact targets, added⟩
  | .negative (neg := hneg) =>
    intro L hb
    have hrows := hneg L hb
    refine addrs_none hb (fun x hx => ?_) hrows.gl hrows.ex
    rcases List.mem_append.mp hx with hx | hx
    · rw [hrows.an] at hx; exact hA0 x hx
    · exact noTarget_of (hrows.ns_soa x hx) (by decide)

theorem nt_node (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {z : Usize} (hzlen : z.val < s.zones_len.val)
    {a l : Usize} {s1 rp1}
    (hnode : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len =
      ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
  obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw (hR.head first) z at_ len hzlen m hR.named.1
    hR.named.2.2 hnode
  have hNx93 := hnext a l rfl
  obtain ⟨c, y, _, hNx93c⟩ := hNx93.cname
  have hyr := hNx93c.rr
  have hck := hNx93c.kind
  have hI1 := hNx93c.inv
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
  have hZ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨rest, hx⟩ := hZ.rest
  have hzl := hZ.zl; have hzlen := hZ.zlen; have hcont := hZ.cont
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
  · have hDn140 := hnext a l hr; obtain ⟨A1, hDn140c⟩ := hDn140; have hA1 := hDn140c.answer; have hI1 := hDn140c.inv
    exact ⟨_, hI1, hNS A1 (hNA A1 hA1)⟩
  · obtain ⟨A1, hDd⟩ := hdone hr
    have hA1 := hDd.answer
    have hc := hDd.out
    rcases hc with hL | hS
    · have hI1 := hL.inv
      exact aout_ainv MI hI1 (hNA A1 hA1)
    · have hI2 := hS.inv
      exact aout_ainv MI hI2 (hNS A1 (hNA A1 hA1))

theorem nt_absent (hlaw : DnsResponderArena.MemoryLawful MI) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) (hA : NT A) {st : Slice U8} {best z : Usize}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hzone : responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best))
    (hz : responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z)
    (ho : responder.store.Server.cut_of MI s z st at_ = ok none)
    (_hb3 : responder.store.Server.name_exists MI s z st at_ = ok false) (ask : responder.Ask) {a l : Usize} {s1 rp1}
    (habs : responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask =
      ok (.Ok (.Next a l), s1, rp1)) :
    ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
  have hg := hR.ainv.good
  have hZ := rzone MI hlaw hR hst hzone hz ho
  obtain ⟨rest, hx⟩ := hZ.rest
  have hzl := hZ.zl; have hzlen := hZ.zlen; have hcont := hZ.cont
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := (DnsResponderLookupFrame.absent_moves MI hlaw _ Ls s { rp with aa := first || rp.aa } z at_ len ask
    le_rfl hLs (DnsResponderLookup.storeGood_rowsShort MI hlaw hg)
    (DnsResponderLookupChain.name_in MI hlaw hR.named hLs) habs).1
  have hout := DnsResponderLookupAbsent.absent_spec MI hlaw (hR.head first) hR.rcode z hzlen at_ len m hR.named
    ask habs
  have hf := DnsResponderLookupNegative.zone_rr_facts MI hg z.val hzl
  have hwild : ∀ src wanted cn, DnsResponderLookupAbsent.WildOut MI config held z rp.qtype wanted cn src m A (first || rp.aa)
      (.Ok (.Next a l)) s1 rp1 → ∃ A1, DnsResponderLookupNegative.AInv MI config held .Answer A1 s1 rp1 ∧ NT A1 := by
    intro src wanted cn hw
    obtain ⟨t, L, w⟩ := hw.2 a l rfl
    have hni := w.nameAt; have hinv := w.inv; have hB := w.built; have hrc1 := w.rcode; have haa1 := w.aa
    obtain ⟨N, hN, hNs⟩ := w.wildAn
    have hall := w.covered; have hq5 := w.ne_cname; have hq255 := w.ne_any
    obtain ⟨j, y, hcr⟩ := w.row
    have hat := hcr.atSrc; have hy5 := hcr.isCname; have hyt := hcr.target
    have hsrc : ∀ j y, DnsResponderLookupNegative.AtSrc MI s1 z wanted cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 ∧ Dns.Name.Equiv y.name src := by
      intro j y hat
      have hat' := DnsResponderLookupNegative.AtSrc.keeps' hmv.keeps hat
      exact ⟨hat'.mem_zone, hat'.owner⟩
    obtain ⟨hyM, hys⟩ := hsrc j y hat
    have hI1 : DnsResponderLookupNegative.AInv MI config held .Answer L.an s1 rp1 := by
      exact DnsResponderLookupNegative.AInv.ofInv hinv (fun L0 hB0 => by rw [DnsResponderLookupNegative.built_unique hB0 hB])
    refine ⟨L.an, hI1, fun x hx => ?_⟩
    rw [hN] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · obtain ⟨j', y', hat', rfl⟩ := hNs x hx
      obtain ⟨hyM', hys'⟩ := hsrc j' y' hat'
      have hce := (DnsResponderLookupChain.zone_rules MI hg z.val hzl).cname_exclusive y hyM hy5 y' hyM'
        (DnsResponderLookupChain.eqv_trans' hys' (eqv_symm hys)) ((hf y' hyM').1.trans (hf y hyM).1.symm)
      rcases hce with h | h | h | h | h | ⟨h, -⟩ <;> exact noTarget_of h (by decide)
  rcases hout with ⟨k, -, -, hk⟩ | ⟨-, hn⟩
  · obtain ⟨-, -, hw, hn⟩ := hk
    exact (Classical.em _).elim (fun ho' => by obtain ⟨wanted, cn, -, -, hw'⟩ := hw ho'; exact hwild _ wanted cn hw')
      (fun ho' => absurd rfl ((hn ho').2 a l))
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
    have hZ := rzone MI hlaw hR hst hzone hz ho
    have hzl := hZ.zl; have hzlen := hZ.zlen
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
    obtain ⟨hs1, run⟩ := (DnsEffect.Responder.Resolve.outside_effect MI _ _ _ _ _).mp hout
    subst hs1
    cases run with
    | blocked view isBlocked => exact aout_ainv MI (hR.ainv.head responder.write.NXDOMAIN rp.aa true) hA
    | refused view notBlocked => exact aout_ainv MI (hR.ainv.head responder.write.REFUSED rp.aa rp.blocked) hA
  | outsideLater hf _ hst hzone => exact aout_ainv MI hR.ainv hA
  | referral _ hst hzone hz ho hb hnds href =>
    obtain ⟨-, -, -, hI'⟩ := DnsResponderLookupNegative.referral_ainv MI hlaw hR.ainv (by simp [rank]) _ _ href
    have hI' := hI' rfl
    have hN := referral_addrs MI hlaw hR.ainv hR.rc (by simp [rank]) _ _ href rfl
    intro L hbL
    refine ⟨fun x hx nm six hat => ?_, (hN L hbL).2⟩
    rcases List.mem_append.mp hx with hx' | hx'
    · rw [hI'.an_eq hbL] at hx'
      rw [built_target hbL hx (hA x hx')] at hat
      cases hat
    · exact (hN L hbL).1 x hx' nm six hat
  | dsNode hfr hst hzone hz ho hb hqd hn =>
    rename_i st best z cut
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    have hzlen : z.val < s.zones_len.val := by
      rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
    exact aout_of_adone MI hlaw hA (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl) hO
  | node _ hst hzone hz ho hb2 hn =>
    have hZ := rzone MI hlaw hR hst hzone hz ho
    have hzl := hZ.zl; have hzlen := hZ.zlen
    exact aout_of_adone MI hlaw hA (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl) hO
  | ent _ hst hzone hz ho hb2 hb3 hneg =>
    have hZ := rzone MI hlaw hR hst hzone hz ho
    have hzl := hZ.zl; have hzlen := hZ.zlen
    exact aout_of_adone MI hlaw (config := config) hA (.negative (neg_end MI hlaw (hR.head first) _ hzlen _ hneg)) hO
  | dname _ hst hzone hz ho _ hb3 hda hn => exact (nt_dname MI hlaw hR hA hst hzone hz ho hda hn).2 rfl
  | absent _ hst hzone hz ho _ hb3 hda hn =>
    have hZ := rzone MI hlaw hR hst hzone hz ho
    have hzl := hZ.zl; have hzlen := hZ.zlen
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

/-- A complete answer of the zone lookup changes only the stage and the sections. -/
theorem done_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config s any query ask m q Q asked t len1 s1 self1 rp1 L}
    (hc : DnsResponderLookupDone.DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L) :
    Keeps MI 0 (DnsResponderLookup.staged0 s t) self1 := by
  obtain ⟨I0, -, hn0, -⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw (DnsResponderLookup.staged0 s t)
  have inStage := DnsResponderLookupChain.name_in MI hlaw hn0 hLs
  exact (follow_moves MI hlaw 0 Ls _ _ ask (Nat.zero_le _) hLs
    (DnsResponderLookup.storeGood_rowsShort MI hlaw I0.good) ⟨(Nat.le_add_left _ _).trans inStage.1, inStage.2⟩
    hc.follow_ok).1.keeps

/-- The additional section of every complete answer of the zone lookup. -/
theorem done_additional (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
      DnsResponderLookupDone.DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      Addrs (UsableNow MI s) (dataOf MI s).held L := by
  intro config s any query ask m q Q asked t len1 s1 self1 rp1 L hc
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  have hq1 := hc.question_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq; have hB := hc.built
  have hR : RInv MI config (dataOf MI (DnsResponderLookup.staged0 s t)).held q [] q.qname (DnsResponderLookup.staged0 s t)
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked any) 0#usize
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked any).qname_len :=
    { ainv := I0, named := hn0, rcode := hrc0, qtype := hkind, qclass := hclass, rc := rc_nil _ _ }
  have H := awalk MI hlaw m hq1 ask hF [] q.qname hR (fun x hx => by cases hx)
  have H := H L hB
  rw [usableNow_keeps (done_keeps MI hlaw hc)] at H
  exact H

/-- RFC 1035 3.3 and RFC 3596 3 for every complete answer of the zone lookup
(`DoneGroups.addrs`): for each NS, MD, MF, MB, MX and SRV RR in the answer
or authority section, every A RR (and for NS, MX and SRV every AAAA RR) that
the server may use for its target in its CLASS is in the answer or additional
section, and the additional section has no other RR (RFC 2181 6.1, RFC 1034
4.3.2 step 6). -/
theorem done_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
      DnsResponderLookupDone.DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      Dns.AdditionalAddresses (UsableNow MI s) (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L) ∧
        Dns.AdditionalLocal (UsableNow MI s) (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L) := by
  intro config s any query ask m q Q asked t len1 s1 self1 rp1 L hc
  obtain ⟨targets, added⟩ := done_additional MI hlaw hc
  have hadd : (DnsResponderLookupDone.fullOf config.udp_payload Q rp1 q L).additionalRRs = L.gl ++ L.ex :=
    DnsResponderTrunc.reply_additionalRRs _ _ _ _ _ _
  refine ⟨fun r hr n six ht a ha hn hcl hty => ?_, fun r hr _ => ⟨r, (added r (hadd ▸ hr)).1, sameRR_refl r⟩⟩
  obtain ⟨y, hy, hya⟩ := targets r hr n six ht a ha hn hcl hty
  exact ⟨y, by rw [hadd]; show y ∈ L.an ++ (L.gl ++ L.ex); rw [← List.append_assoc]; exact hy, hya⟩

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
    {config : responder.Config} {s : responder.Server M Z R B O S X} {any : responder.write.AnyAnswer}
    {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DnsResponderLookupDone.DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L)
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


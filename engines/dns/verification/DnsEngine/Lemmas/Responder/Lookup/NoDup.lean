import DnsEngine.Effect.Responder.Resolve.Referral
import DnsEngine.Effect.Responder.Resolve.AddressesOf
import DnsEngine.Effect.Responder.Resolve.Addresses
import DnsEngine.Lemmas.Responder.Lookup.NoDupBase
import DnsEngine.Lemmas.Responder.Lookup.Sets.AWalk2

/-! # No two copies of one RR in a section (RFC 2181 5)

RFC 2181 5: "the same RR ... should not appear more than once" in a
response. `DnsResponderLookupSets.done_noDup_of` gives `DoneGroups.noDup`
from no two copies within each section; this file proves those.

* `nodup_rows`: two rows of one zone hold different RRs
  (`DnsResponderStore.StoreGood.nodup`).
* `addresses_walk_x`, `additional_x`, `referral_x`: the address passes add
  no copy of an RR already in the glue or other addresses (`record_in_reply`
  saying no); `referral` adds the cut's NS RRs in row order, each once.
* `twalk`: a completed walk ends with no two copies in the authority, glue
  and other address sections. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupSets

namespace DnsResponderLookupNoDup

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-! ## The address passes -/

/-- The rows of `rp` stand only for RRs with authority section `N` and no
two copies of one RR among the glue and other addresses. -/
def XK (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (N : List Dns.RR) : Prop :=
  ∀ L, Built MI s rp L → ND (L.gl ++ L.ex) ∧ L.ns = N

theorem xk_add {L : Secs} {part : responder.resolve.Part} (hpart : 2 ≤ rank part) {y : Dns.RR}
    {N : List Dns.RR} (h : ND (L.gl ++ L.ex) ∧ L.ns = N) (hy : ∀ x ∈ L.gl ++ L.ex, ¬ Dns.SameRR x y) :
    ND ((L.add part y).gl ++ (L.add part y).ex) ∧ (L.add part y).ns = N := by
  cases part with
  | Answer => simp [rank] at hpart
  | Authority => simp [rank] at hpart
  | Glue => exact ⟨nd_mid h.1 hy, h.2⟩
  | Extra =>
    refine ⟨?_, h.2⟩
    show ND (L.gl ++ (L.ex ++ [y]))
    rw [← List.append_assoc]
    exact nd_snoc h.1 hy

/-- The walk of `addresses_of` keeps `XK`: a record it adds is in no glue or
other address yet (`record_in_reply` said no). -/
theorem addresses_of_walk_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {t : Usize} {six : Bool} {cls : U16}
    {part : responder.resolve.Part} (hpart : 2 ≤ rank part) (N : List Dns.RR) {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part s rp i r s' rp') :
    Inv MI config held ph s rp → rank ph ≤ rank part → XK MI s rp N → r = .Ok () → XK MI s' rp' N := by
  induction w generalizing ph with
  | done past => exact fun _ _ hS _ => hS
  | pass at_ step rest ih => exact ih
  | present at_ rrset record inReply step rest ih => exact ih
  | @added s s1 s' rp rp1 rp' i i1 d row res at_ rrset record add step rest ih =>
    intro hI hph hS
    cases at_ with
    | wanted lt hrow wanted octets view owner =>
      have _hadd := add_inv MI hlaw hI part hph i .Own [] lt (fun a l h => by cases h)
        (addrRow_of_test MI hlaw hI.good part i lt hrow wanted) add
      obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
      obtain ⟨L, hR304⟩ := hI.rows; have hb := hR304.built; have ho := hR304.isOpen
      have hS1 : XK MI s1 rp1 N := by
        intro L' hb'
        have hAB3 := add_built MI hlaw hI.good rp L part i .Own [] lt hb (open_mono ho hph)
          (fun a l h => by cases h) add
        have hadd' := hAB3.on_ok
        obtain ⟨hil, y, hAA5⟩ := hadd' _ rfl; have hy := hAA5.rr
        have hbL := hAA5.built
        rw [← DnsResponderLookupNegative.built_unique hbL hb']
        obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hI.good.sizes.records i lt
        rw [hrec, ok.injEq] at hrow
        subst hrow
        obtain ⟨y', hy'⟩ := hI.good.rows _ (List.getElem_mem hil')
        have hyy : y' = y := Option.some.inj (hy'.rr.symm.trans hy)
        subst hyy
        exact xk_add hpart (hS L hb) (record_in_reply_false MI hlaw hI.good hb _ hy' record)
      exact ih I1 le_rfl hS1
  | full at_ rrset record add => exact fun _ _ _ h => by cases h

theorem addresses_of_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : Usize) (six : Bool) (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue))
    (N : List Dns.RR) (hq : XK MI s rp N) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    r = .Ok () → XK MI s' rp' N :=
  addresses_of_walk_x MI hlaw (part := addrPart glue) (by unfold addrPart; split <;> simp [rank]) N
    ((DnsEffect.Responder.Resolve.addresses_of_effect MI s rp t six cls glue r s' rp').mp h) hI hph hq

/-- The walk of `addresses` keeps `XK`. -/
theorem addresses_walk_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {upto : Usize} {pick : responder.resolve.Pick}
    (N : List Dns.RR) {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {n : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.Addresses.Walk MI upto pick s rp n r s' rp') :
    Inv MI config held ph s rp → rank ph ≤ rank (pickPart pick) → XK MI s rp N → r = .Ok () →
      XK MI s' rp' N := by
  have hgp := DnsResponderLookupBuilt.addrPart_glueOf pick
  induction w generalizing ph with
  | done past => exact fun _ _ hq _ => hq
  | noTarget at_ step rest ih => exact ih
  | notTaken at_ notTaken step rest ih => exact ih
  | taken at_ taken addrs step rest ih =>
    intro hI hph hq
    obtain ⟨hs1, hI1⟩ := addresses_of_inv MI hlaw hI _ _ _ _ (by rw [hgp]; exact hph) addrs
    have Q1 := addresses_of_x MI hlaw hI _ _ _ _ (by rw [hgp]; exact hph) N hq addrs rfl
    have I1 := hI1 rfl
    rw [hgp] at I1
    exact ih I1 le_rfl Q1
  | full at_ taken addrs => exact fun _ _ _ h => by cases h

/-- `additional` from a reply with nothing past the answer section: nothing
in the authority section, no two copies among the other addresses. -/
theorem additional_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) (hr : r = .Ok ()) :
    XK MI s' rp' [] := by
  have hI0 := hI
  have _hs12 := hI; have hg := _hs12.good; have hd := _hs12.data; obtain ⟨L, hR305⟩ := _hs12.rows; have hb := hR305.built; have hf := hR305.allFrom; have ho := hR305.isOpen
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hq0 : XK MI s rp [] := by
    intro L' hb'
    rw [← DnsResponderLookupNegative.built_unique hb hb']
    exact ⟨by rw [hg0, he0]; exact List.Pairwise.nil, hn0⟩
  rw [DnsEffect.Responder.Resolve.additional_eq, DnsEffect.Responder.Resolve.addresses_effect] at h
  exact addresses_walk_x MI hlaw [] h hI0 (by simp [rank, pickPart]) hq0 hr

/-! ## `referral` -/

/-- The end of `referral` (the glue, then the other addresses) from a reply
with nothing past the authority section: the authority section kept, no two
copies among the glue and other addresses. -/
theorem referral_tail_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Authority) (fr upto : Usize) {s1 rp1}
    (h1 : responder.resolve.Server.addresses MI s rp fr upto .Glue = ok (.Ok (), s1, rp1)) {r s' rp'}
    (h : responder.resolve.Server.addresses MI s1 rp1 fr upto .NotGlue = ok (r, s', rp')) :
    r = .Ok () → ∀ L0, Built MI s rp L0 → XK MI s' rp' L0.ns := by
  intro hr L0' hb0'
  obtain ⟨L0, hR306⟩ := hI.rows; have hb0 := hR306.built; have ho0 := hR306.isOpen
  rw [← DnsResponderLookupNegative.built_unique hb0 hb0']
  have ho1 : L0.gl = [] ∧ L0.ex = [] := open_mono ho0 hph
  have hq0 : XK MI s rp L0.ns := fun L' hb' => by
    rw [← DnsResponderLookupNegative.built_unique hb0 hb']
    exact ⟨by rw [ho1.1, ho1.2]; exact List.Pairwise.nil, rfl⟩
  have hph' : rank ph ≤ rank (pickPart .Glue) := by cases ph <;> simp_all [rank, pickPart]
  obtain ⟨hs1, hI1⟩ := addresses_inv MI hlaw hI fr upto .Glue hph' h1
  rw [DnsEffect.Responder.Resolve.addresses_effect] at h1 h
  have Q1 := addresses_walk_x MI hlaw L0.ns h1 hI hph' hq0 rfl
  exact addresses_walk_x MI hlaw L0.ns h (hI1 rfl) (by simp [rank, pickPart]) Q1 hr

/-- The authority section so far: no two copies, each RR a row before `i`
of zone `z`. -/
def NK (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (z : Usize) (i : Nat) : Prop :=
  ∀ L, Built MI s rp L → ND L.ns ∧ ∀ x ∈ L.ns, ∃ j < i, ∃ hj : j < (recordRows MI s).length,
    ((recordRows MI s)[j]'hj).zone = z ∧ rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some x

/-- What a completed walk of `referral` leaves: no two copies in the authority
section, nor among the glue and other addresses. -/
def TOut (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop :=
  ∀ L, Built MI s rp L → ND L.ns ∧ ND (L.gl ++ L.ex)

theorem tout_of_xk {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {MI : responder.Memory M Z R B O S X} {N : List Dns.RR} (hN : ND N) (h : XK MI s rp N) : TOut MI s rp :=
  fun L hb => by obtain ⟨h1, h2⟩ := h L hb; exact ⟨by rw [h2]; exact hN, h1⟩

/-- The walk of `referral` from a reply whose authority section holds only
rows of zone `z` before `i`, each once: it ends with no two copies in the
authority section, nor among the glue and other addresses. -/
theorem referral_walk_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z owner : Usize} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.Referral.Walk MI z owner s rp i r s' rp') :
    Inv MI config held ph s rp → rank ph ≤ rank .Authority → NK MI s rp z i.val → r = .Ok () →
      TOut MI s' rp' := by
  induction w generalizing ph with
  | pass cut step rest ih =>
    intro hI hph hK
    refine ih hI hph (fun L hb => ?_)
    obtain ⟨h1, h2⟩ := hK L hb
    exact ⟨h1, fun x hx => by obtain ⟨j, hj, r⟩ := h2 x hx; exact ⟨j, by omega, r⟩⟩
  | @added s s1 s' rp rp1 rp' i i1 d row res cut add step rest ih =>
    intro hI hph hK
    cases cut with
    | ns lt hrow isNs octets owned =>
      have _hadd := add_inv MI hlaw hI .Authority hph i .Own [] lt
        (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) add
      obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
      obtain ⟨erows, eoct, -, -⟩ := DnsResponderLookupExact.keeps_rows MI _hadd.moves.keeps
      have hK1 : NK MI s1 rp1 z i1.val := by
        obtain ⟨L, hR307⟩ := hI.rows; have hb := hR307.built; have ho := hR307.isOpen
        have hAB4 := add_built MI hlaw hI.good rp L .Authority i .Own [] lt hb
          (open_mono ho hph) (fun a l h => by cases h) add
        have hadd' := hAB4.on_ok
        obtain ⟨hil, y, hAA6⟩ := hadd' _ rfl; have hy := hAA6.rr
        have hbL := hAA6.built
        obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hI.good.sizes.records i lt
        rw [hrec, ok.injEq] at hrow
        subst hrow
        have hzi : ((recordRows MI s)[i.val]'hil).zone = z := by
          simp only [DnsEffect.Responder.Resolve.nsOfZone, Bool.and_eq_true, decide_eq_true_eq] at isNs
          exact isNs.1
        intro L' hb'
        rw [← DnsResponderLookupNegative.built_unique hbL hb']
        obtain ⟨hnd, hfrom⟩ := hK L hb
        rw [erows, eoct]
        refine ⟨nd_snoc hnd fun x hx => ?_, fun x hx => ?_⟩
        · obtain ⟨j, hj, hjl, hjr⟩ := hfrom x hx
          obtain ⟨hjz, hjx⟩ := hjr
          exact nodup_rows MI hI.good hj hil (by rw [hjz, hzi]) hjx hy
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨j, hj, hjl, hjr⟩ := hfrom x hx
            exact ⟨j, by omega, hjl, hjr⟩
          · rw [List.mem_singleton] at hx; subst hx
            exact ⟨i.val, by omega, hil, And.intro hzi hy⟩
      exact ih I1 le_rfl hK1
  | full cut add => exact fun _ _ _ h => by cases h
  | glueFull past stop_ glue => exact fun _ _ _ h => by cases h
  | tail past stop_ glue others =>
    intro hI hph hK hr
    obtain ⟨L0, hR308⟩ := hI.rows; have hb0 := hR308.built
    exact tout_of_xk (hK L0 hb0).1 (referral_tail_x MI hlaw hI hph _ _ glue others hr L0 hb0)

/-- `referral` from a reply with nothing past the answer section. -/
theorem referral_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    r = .Ok () → TOut MI s' rp' := by
  cases (DnsEffect.Responder.Resolve.referral_effect MI s rp z cut r s' rp').mp h with
  | mk read walk =>
    have hI' := hI.head responder.write.NOERROR rp.aa rp.blocked
    refine referral_walk_x MI hlaw walk hI' (by simp [rank]) (fun L hb => ?_)
    have _hs8 := hI'; obtain ⟨L0, hR103⟩ := _hs8.rows; have hb0 := hR103.built
    rw [← DnsResponderLookupNegative.built_unique hb0 hb, hR103.isOpen.1]
    exact ⟨List.Pairwise.nil, fun x hx => by cases hx⟩

/-! ## The walk's last name -/

theorem tout_inv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp) :
    TOut MI s rp := by
  have _hs7 := hI; obtain ⟨L0, hR104⟩ := _hs7.rows; have hb0 := hR104.built
  intro L hb
  rw [← DnsResponderLookupNegative.built_unique hb0 hb, hR104.isOpen.1, hR104.isOpen.2.1, hR104.isOpen.2.2]
  exact ⟨List.Pairwise.nil, List.Pairwise.nil⟩

theorem tout_of_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hD : ADone MI config held A0 s' rp') : TOut MI s' rp' := by
  match hD with
  | .additional (inv := hI1) (addl := hadd) => exact tout_of_xk List.Pairwise.nil (additional_x MI hlaw hI1 hadd rfl)
  | .negative (neg := hneg) =>
    intro L hb
    have nr := hneg L hb
    refine ⟨?_, by rw [nr.gl, nr.ex]; exact List.Pairwise.nil⟩
    match hl : L.ns, nr.ns_one with
    | [y], _ => exact nd_single y

section TWalk

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
  {qn : Dns.Question}

theorem twalk_done (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    TOut MI s' rp' := by
  have hg := hR.ainv.good
  have hnI : NameIn MI s { rp with aa := first || rp.aa } at_ len :=
    hR.named.nameIn.head rp.rcode (first || rp.aa) rp.blocked
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol => exact tout_inv (hR.ainv.head responder.write.SERVFAIL rp.aa rp.blocked).toInv
  | outsideFirst hf hst hzone hout =>
    obtain ⟨hs1, st', bl, _hr5⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
    obtain ⟨-, -, hrp⟩ := _hr5
    rw [hs1, hrp]
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact tout_inv (hR.ainv.head responder.write.REFUSED rp.aa rp.blocked).toInv
    · simp only [↓reduceIte]
      exact tout_inv (hR.ainv.head responder.write.NXDOMAIN rp.aa true).toInv
  | outsideLater hf _ hst hzone => exact tout_inv hR.ainv.toInv
  | referral _ hst hzone hz ho hb hnds href => exact referral_x MI hlaw hR.ainv.toInv _ _ href rfl
  | dsNode hfr hst hzone hz ho hb hqd hn =>
    rename_i st best z cut
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    have hzlen : z.val < s.zones_len.val := by
      rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
    exact tout_of_adone MI hlaw (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl)
  | node _ hst hzone hz ho hb2 hn =>
    have hzlen := (rzone MI hlaw hR hst hzone hz ho).zlen
    exact tout_of_adone MI hlaw (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl)
  | ent _ hst hzone hz ho hb2 hb3 hneg =>
    have hzlen := (rzone MI hlaw hR hst hzone hz ho).zlen
    exact tout_of_adone MI hlaw (config := config) (held := held)
      (.negative (neg_end MI hlaw (hR.head first) _ hzlen _ hneg))
  | dname _ hst hzone hz ho _ hb3 hda hdn =>
    have rz := rzone MI hlaw hR hst hzone hz ho
    obtain ⟨rest, hx⟩ := rz.rest
    have hzl := rz.zl; have hzlen := rz.zlen; have hcont := rz.cont
    obtain ⟨hj0, y0, _hdas⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg _ _
      at_ m rest hR.named.1 hx _ hda
    have hd_lt := _hdas.in_records; have hrr0 := _hdas.rr_eq; have hzz := _hdas.zone_eq; have hkk := _hdas.kind_dname
    obtain ⟨hil, y, t, _hda⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first)
      _ at_ len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
    have hyr := _hda.rr_eq; have hy39 := _hda.type_dname; have hdone := _hda.on_done; have hnext := _hda.on_next
    obtain ⟨A1, hDd⟩ := hdone rfl
    have hA1 := hDd.answer
    have hc := hDd.out
    rcases hc with hL | hS
    · have hI1 := hL.inv
      exact tout_inv hI1.toInv
    · have hc' := hS.inv
      exact tout_inv hc'.toInv
  | absent _ hst hzone hz ho _ hb3 hda hn =>
    have hzlen := (rzone MI hlaw hR hst hzone hz ho).zlen
    exact tout_of_adone MI hlaw (absent_adone MI hlaw (hR.head first) _ at_ len hzlen hnI ask hn rfl)

/-- The walk of `Server::follow`, name by name (`Follows`), ends with no two
copies of one RR in the authority section, nor among the glue and other
addresses. -/
theorem twalk (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ A m, RInv MI config held qn A m s rp at_ len → TOut MI s' rp' := by
  induction hf with
  | done h => intro A m hR; exact twalk_done MI hlaw q hq ask hR h
  | next h1 _ ih =>
    intro A m hR
    obtain ⟨A1, t, hR1⟩ := rwalk_next MI hlaw q hq ask hR h1
    exact ih A1 t hR1

end TWalk

/-- No two copies of one RR in the authority section, nor among the glue
and other addresses, of a complete answer (RFC 2181 5). -/
theorem done_tail (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DnsResponderLookupContent.DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L) :
    L.ns.Pairwise (fun a b => ¬ Dns.SameRR a b) ∧ L.gl.Pairwise (fun a b => ¬ Dns.SameRR a b) ∧
      L.ex.Pairwise (fun a b => ¬ Dns.SameRR a b) := by
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  have hq1 := hc.question_eq; have hkind := hc.kind_eq; have hclass := hc.class_eq; have hB := hc.built
  have hR : RInv MI config (dataOf MI (DnsResponderLookup.staged0 s t)).held q [] q.qname
      (DnsResponderLookup.staged0 s t)
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked) 0#usize
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len :=
    { ainv := I0, named := hn0, rcode := hrc0, qtype := hkind, qclass := hclass, rc := rc_nil _ _ }
  obtain ⟨hns, hx⟩ := twalk MI hlaw m hq1 ask hF [] q.qname hR L hB
  exact ⟨hns, (List.pairwise_append.mp hx).1, (List.pairwise_append.mp hx).2.1⟩

end DnsResponderLookupNoDup

#print axioms DnsResponderLookupNoDup.nodup_rows
#print axioms DnsResponderLookupNoDup.additional_x
#print axioms DnsResponderLookupNoDup.referral_x
#print axioms DnsResponderLookupNoDup.twalk
#print axioms DnsResponderLookupNoDup.done_tail

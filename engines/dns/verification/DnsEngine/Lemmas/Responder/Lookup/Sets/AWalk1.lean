import DnsEngine.Effect.Responder.Resolve.Node
import DnsEngine.Effect.Responder.Resolve.Wildcard
import DnsEngine.Effect.Responder.Resolve.Absent
import DnsEngine.Effect.Responder.Resolve.Closest
import DnsEngine.Effect.Responder.Resolve.Nxdomain
import DnsEngine.Effect.Responder.Resolve.Referral
import DnsEngine.Effect.Responder.Resolve.Addresses
import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes
import DnsEngine.Lemmas.Responder.Lookup.Fields
import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname
import DnsEngine.Lemmas.Responder.Lookup.Absent.Base
import DnsEngine.Lemmas.Responder.Lookup.Tail.Base

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupSets
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-! ## The walk: every answer and authority RR's target has its addresses (RFC 1035 3.3, RFC 3596 3) -/

section AWalk

/-- A TYPE whose RDATA names no host for additional section processing: not
NS, MD, MF, MB, MX or SRV (`Dns.additionalTarget`). -/
structure NoTarget (x : Dns.RR) : Prop where
  ne_ns : x.type.val ≠ 2
  ne_md : x.type.val ≠ 3
  ne_mf : x.type.val ≠ 4
  ne_mb : x.type.val ≠ 7
  ne_mx : x.type.val ≠ 15
  ne_srv : x.type.val ≠ 33

/-- Every RR of `A` has a `NoTarget` TYPE. -/
def NT (A : List Dns.RR) : Prop := ∀ x ∈ A, NoTarget x

theorem target_none {x : Dns.RR}
    (hfits : Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata) (hn : NoTarget x) :
    Dns.additionalTarget x = none := by
  have h2 := hn.ne_ns; have h3 := hn.ne_md; have h4 := hn.ne_mf
  have h7 := hn.ne_mb; have h15 := hn.ne_mx; have h33 := hn.ne_srv
  unfold Dns.additionalTarget
  split
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).ns hfm) h2
  · rename_i p n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).mx hfm) h15
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).mb hfm) h7
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).md hfm) h3
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).mf hfm) h4
  · split
    · rename_i hc
      exact absurd hc.1 h33
    · rfl
  · rfl

/-- Every answer and authority RR a reply's rows stand for has RDATA of its
TYPE's format. -/
theorem secs_fits {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) :
    ∀ x ∈ L.an ++ L.ns, Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨st, rows, _hba⟩ := id hb; have hst := _hba.stage_ref; have hrows := _hba.sections_ref
  obtain ⟨hnr, hx', hr⟩ := row_of_secs hst hrows hb n (by simpa using hn)
  exact hr.rdata_fits

theorem built_target {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) {x : Dns.RR} (hx : x ∈ L.an ++ L.ns)
    (hn : NoTarget x) : Dns.additionalTarget x = none :=
  target_none (secs_fits hb x hx) hn

theorem ainv_eq {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph ph' : responder.resolve.Part} {A A' : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h1 : DnsResponderLookupNegative.AInv MI config held ph A s rp)
    (h2 : DnsResponderLookupNegative.AInv MI config held ph' A' s rp) : A = A' := by
  obtain ⟨L, hb⟩ := h1.toInv.built
  rw [← h1.an_eq hb, ← h2.an_eq hb]

theorem i32_succ {added a1 : I32} (hp : 0 ≤ added.val) (h : added + 1#i32 = ok a1) :
    0 ≤ a1.val ∧ a1 ≠ 0#i32 := by
  have := DnsResponderLookupExact.i32_add_val h
  have h1v : (1#i32 : I32).val = 1 := rfl
  rw [h1v] at this
  refine ⟨by omega, fun he => ?_⟩
  rw [he] at this
  have h00 : (0#i32 : I32).val = 0 := rfl
  rw [h00] at this
  omega

theorem i32_zero_pos : (0 : Int) ≤ (0#i32 : I32).val := le_of_eq rfl

/-- The answer section as it was, one SOA RR in the authority section and
nothing after it: the end of `negative`. -/
structure NegRows (A : List Dns.RR) (L : Secs) : Prop where
  an : L.an = A
  ns_soa : ∀ x ∈ L.ns, x.type.val = Dns.RRType.soa
  ns_one : L.ns.length = 1
  gl : L.gl = []
  ex : L.ex = []

/-- `NegRows` of every row list the reply stands for. -/
def NegEnd (MI : responder.Memory M Z R B O S X) (A : List Dns.RR) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∀ L', Built MI s' rp' L' → NegRows A L'

theorem neg_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A s rp)
    (z : Usize) (hz : z.val < s.zones_len.val) (rc : U16) {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rc = ok (.Ok (), s', rp')) : NegEnd MI A s' rp' := by
  obtain ⟨_hns⟩ := DnsResponderLookupAbsent.negative_soa MI hlaw hI (by simp [rank]) z hz rc h
  have hzl := _hns.hzl; have hsl := _hns.hsl; let y := _hns.rr; let L := _hns.before; let L' := _hns.after; let sent := _hns.sent
  have hty := _hns.type_soa; have hb := _hns.built_before; have hb' := _hns.built_after
  have han := _hns.an_after; have hns := _hns.ns_after; have hsent := _hns.sent_eq
  have hfin := (((DnsResponderLookupTail.negative_fin MI hlaw hI.toInv (A := A)
    (fun L2 hb2 => hI.an_eq hb2)
    z hz rc h).2 rfl).1 L' hb').1
  obtain ⟨L0, hb0⟩ := hI.toInv.built
  have ho0 := hI.toInv.open_ hb0
  obtain ⟨hn0, -, -⟩ := ho0
  have e := DnsResponderLookupNegative.built_unique hb0 hb
  have hns1 : L'.ns = [sent] := by rw [hns, ← e, hn0, List.nil_append]
  have hsoa : sent.type.val = Dns.RRType.soa := by dsimp only [sent]; rw [hsent]; exact hty
  intro L2 hb2
  rw [← DnsResponderLookupNegative.built_unique hb' hb2]
  have hge : L'.gl = [] ∧ L'.ex = [] := by
    rcases hfin with ⟨h0, -⟩ | ⟨hg, he, -⟩ | ⟨on, hn, -⟩
    · rw [hns1] at h0; cases h0
    · exact ⟨hg, he⟩
    · have := (hn sent (by rw [hns1]; exact List.mem_singleton_self _)).1
      rw [hsoa] at this; exact absurd this (by decide)
  obtain ⟨hgl, hex⟩ := hge
  exact {
    an := han,
    ns_soa := fun x hx => by rw [hns1, List.mem_singleton] at hx; rw [hx]; exact hsoa,
    ns_one := by rw [hns1]; rfl,
    gl := hgl,
    ex := hex }

/-- How a name's scan ends when it completes the answer: `additional` from a
reply with nothing past the answer section, or `negative` (`NegEnd`). -/
inductive ADone (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (A : List Dns.RR) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop
  | additional {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      (inv : Inv MI config held .Answer s1 rp1)
      (addl : responder.resolve.Server.additional MI s1 rp1 = ok (.Ok (), s', rp'))
  | negative (neg : NegEnd MI A s' rp')

/-- `additional` keeps the answer and authority sections. -/
theorem additional_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) (hr : r = .Ok ()) :
    ∀ L0, Built MI s rp L0 → ∀ L, Built MI s' rp' L → L.an = L0.an ∧ L.ns = L0.ns := by
  have hI0 := hI
  obtain ⟨L, hb⟩ := hI.built
  have ho := hI.open_ hb
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hq0 : DnsResponderLookupTail.QK MI s rp (pickPart .All) L.an [] [] held := by
    intro L' hb'
    rw [← DnsResponderLookupNegative.built_unique hb hb']
    exact {
      an_sep := fun x hx => by simp [hg0, he0] at hx,
      an_eq := rfl, ns_eq := hn0, gl_eq := fun _ => hg0,
      extra_mem := fun x hx => by simp [hg0, he0] at hx }
  rw [DnsEffect.Responder.Resolve.additional_eq, DnsEffect.Responder.Resolve.addresses_effect] at h
  have hq := DnsResponderLookupTail.addresses_walk_q MI hlaw _ .All L.an [] [] .Answer s rp _ r s' rp' hI0
    (by simp [rank, pickPart]) hq0 h hr
  intro L0 hb0 L' hb'
  rw [← DnsResponderLookupNegative.built_unique hb hb0]
  have _hqk := hq L' hb'
  have h2 := _hqk.an_eq; have h3 := _hqk.ns_eq
  exact ⟨h2, by rw [h3, hn0]⟩

/-- One more record added: the count stays nonnegative and is no longer 0. -/
theorem i32_succ_val {added a1 : I32} (hp : 0 ≤ added.val) (h : a1.val = added.val + 1) :
    0 ≤ a1.val ∧ a1 ≠ 0#i32 := by
  refine ⟨by omega, fun he => ?_⟩
  rw [he] at h
  have h00 : (0#i32 : I32).val = 0 := rfl
  rw [h00] at h
  omega

/-- A call that ends the answer answered `Done` only when it answered `Ok`. -/
theorem doneOr_ok {r : core.result.Result Unit responder.resolve.Full}
    (h : DnsEffect.Responder.Resolve.doneOr r = .Ok .Done) : r = .Ok () := by
  cases r with
  | Ok u => rfl
  | Err e => simp [DnsEffect.Responder.Resolve.doneOr] at h

/-- The walk of `node` over the zone rows: on `Done`, `ADone`. -/
theorem node_walk_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z at_ : Usize} {qtype : U16} {fresh : Bool}
    (A0 : List Dns.RR) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {added : I32}
    {i : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i r s' rp') :
    Inv MI config held .Answer s rp → z.val < s.zones_len.val → 0 ≤ added.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  induction w with
  | pass cell step rest ih => exact ih
  | @put s s1 s' rp rp1 rp' added added1 i i1 row res cell put count step rest ih =>
    intro hI hz hp _
    have hi : i.val < s.records_len.val := by cases cell; assumption
    obtain ⟨hp1, hne1⟩ := i32_succ_val hp count
    cases put with
    | add _ h1 =>
      have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
        (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
      have hm1 := _hadd.moves
      have hzl : s1.zones_len = s.zones_len := by
        exact DnsResponderLookupBuilt.Keeps.zones_len hm1.keeps
      exact ih (_hadd.on_ok _ rfl).1 (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1)
    | once _ h1 =>
      obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
      have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
      have hzl : s1.zones_len = s.zones_len := by
        exact DnsResponderLookupBuilt.Keeps.zones_len hmv.keeps
      exact ih (hadd rfl) (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1)
  | full cell put => exact fun _ _ _ _ h => by cases h
  | nodata past neg =>
    intro hI hz hp h0A h
    rw [doneOr_ok h] at neg
    exact ADone.negative (neg_end MI hlaw (h0A rfl) z hz _ neg)
  | @answered s s1 rp rp1 added i r0 past some addl =>
    intro hI hz hp h0A h
    rw [doneOr_ok h] at addl
    exact .additional hI addl

/-- The walk of `wildcard` over the zone rows: on `Done`, `ADone`. -/
theorem wildcard_walk_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z at_ len star : Usize} {qtype : U16} {cname : Bool}
    (A0 : List Dns.RR) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {next : Option (Usize × Usize)} {added : I32} {i : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.Wildcard.Walk MI z at_ len star qtype cname s rp next added i r s' rp') :
    Inv MI config held .Answer s rp → z.val < s.zones_len.val → NameIn MI s rp at_ len → 0 ≤ added.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  induction w with
  | pass cell step rest ih => exact ih
  | @added s s1 s' rp rp1 rp' next added added1 i i1 d row res cell add count step rest ih =>
    intro hI hz hat hp _
    have hi : i.val < s.records_len.val := by cases cell; assumption
    obtain ⟨hp1, hne1⟩ := i32_succ_val hp count
    obtain ⟨m, hown⟩ := nameIn_owner hat
    have _hadd := add_inv MI hlaw hI .Answer le_rfl i _ m hi hown (addrRow_low _ (by simp [rank])) add
    have hm1 := _hadd.moves
    have hzl : s1.zones_len = s.zones_len := by
      exact DnsResponderLookupBuilt.Keeps.zones_len hm1.keeps
    exact ih (_hadd.on_ok _ rfl).1 (by rw [hzl]; exact hz) (hat.moves hm1 hlaw) hp1
      (fun he => absurd he hne1)
  | full cell add => exact fun _ _ _ _ _ h => by cases h
  | follow past => exact fun _ _ _ _ _ h => by cases h
  | nodata past neg =>
    intro hI hz hat hp h0A h
    rw [doneOr_ok h] at neg
    exact ADone.negative (neg_end MI hlaw (h0A rfl) z hz _ neg)
  | @answered s s1 rp rp1 added i r0 past some addl =>
    intro hI hz hat hp h0A h
    rw [doneOr_ok h] at addl
    exact .additional hI addl

/-- `AInv` through a step that rewrites only the stage. -/
theorem ainv_staged' {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ a, o = some a → ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    DnsResponderLookupNegative.AInv MI config held ph A s' rp' := by
  refine DnsResponderLookupAbsent.ainv_staged hI hshape hm (fun st hst => ?_)
  obtain ⟨t, -, hc⟩ := hshape
  rcases hc with ⟨-, rfl⟩ | ⟨i, ho, -⟩
  · obtain ⟨L, hb⟩ := hI.toInv.built
    obtain ⟨st0, rows, hba⟩ := hb
    have hst' := hba.stage_ref; have hstg := hba.staged_le
    rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
  · exact hle _ ho st hst

theorem nxdomain_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  cases (DnsEffect.Responder.Resolve.nxdomain_effect MI s rp z at_ len ask r s' rp').mp h with
  | blocked view isBlocked neg =>
    intro hd
    rw [doneOr_ok hd] at neg
    exact ADone.negative (neg_end MI hlaw (hI.head rp.rcode rp.aa true) z hz _ neg)
  | missing view notBlocked asks => exact fun h => by cases h
  | negative view notBlocked never neg =>
    intro hd
    rw [doneOr_ok hd] at neg
    exact ADone.negative (neg_end MI hlaw hI z hz _ neg)

/-- `closest`: the wildcard below the closest encloser, or NXDOMAIN. -/
theorem closest_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z : Usize) (hz : z.val < s.zones_len.val) (nm : Usize × Usize) (hn : NameIn MI s rp nm.1 nm.2)
    (ancestor : Usize) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  obtain ⟨at_, len⟩ := nm
  -- what staging `*.` and the encloser keeps: the invariant, the name, the zone
  have key : ∀ {s2 : responder.Server M Z R B O S X} {rp2 : responder.write.Reply},
      DnsEffect.Responder.Resolve.Closest.Staged MI s rp ancestor true s2 rp2 →
      DnsResponderLookupNegative.AInv MI config held .Answer A0 s2 rp2 ∧ NameIn MI s2 rp2 at_ len ∧
        z.val < s2.zones_len.val ∧
        DnsResponderLookupNegative.AInv MI config held .Answer A0 s2 { rp2 with staged := rp.staged } := by
    intro s2 rp2 staged
    cases staged with
    | staged view nameEnd rest_ h1 h2 =>
      obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
      obtain ⟨hm1, ho1, -⟩ := stage_len_moves MI hlaw s rp _ _ _ rp.staged.val le_rfl Ls hLs h1
      have hsh1 := stage_shape MI hlaw s rp _ _ _ h1
      have I1 := ainv_staged' hI hsh1 hm1
        (fun a ha => stage_le hLs (by rw [(ho1 a ha).2.1]; exact (ho1 a ha).2.2))
      have hL1 := hm1.keeps.stageLen hLs hlaw
      obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw _ _ _ _ _ le_rfl Ls hL1 h2
      have hsh2 := stage_again_shape MI hlaw _ _ _ _ h2
      have I2 := ainv_staged' I1 hsh2 hm2
        (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
      have hn2 := (hn.moves hm1 hlaw).moves hm2 hlaw
      have hm12 := hm1.trans (moves_mono hm2 hm1.staged)
      have hz2 : z.val < s2.zones_len.val := by
        rw [DnsResponderLookupBuilt.Keeps.zones_len hm12.keeps]; exact hz
      refine ⟨I2, hn2, hz2, ?_⟩
      obtain ⟨t1, hs1, hc1⟩ := hsh1
      obtain ⟨t2, hs2, hc2⟩ := hsh2
      have e : ({ rp2 with staged := rp.staged } : responder.write.Reply) = rp := by
        rcases hc1 with ⟨-, e1⟩ | ⟨i1, -, e1⟩ <;> rcases hc2 with ⟨-, e2⟩ | ⟨i2, -, e2⟩ <;>
          rw [e2, e1]
      have es : s2 = { s with arenas := { s.arenas with stage := t2 } } := by rw [hs2, hs1]
      rw [e]
      have hm2' : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t2 } }
          { rp with staged := rp.staged } := by
        rw [← es]; exact {
          keeps := hm12.keeps,
          staged := le_rfl,
          qname_len := rfl,
          echo := rfl,
          qtype := rfl,
          qclass := rfl,
          opt := rfl,
          room := hm12.keeps.room (le_refl _) }
      have I3 := DnsResponderLookupExact.ainv_restage MI hlaw hI t2 rp.staged hm2' (fun st hst => by
        obtain ⟨L, hb⟩ := hI.toInv.built
        obtain ⟨st0, rows, hba⟩ := hb
        have hst' := hba.stage_ref; have hstg := hba.staged_le
        rw [hst, ok.injEq] at hst'; subst hst'; exact hstg)
      rw [← es] at I3
      exact I3
  cases (DnsEffect.Responder.Resolve.closest_effect MI s rp z at_ len ancestor ask r s' rp').mp h with
  | full staged => exact fun h => by cases h
  | wildcard staged view held wild =>
    obtain ⟨I2, hn2, hz2, -⟩ := key staged
    cases (DnsEffect.Responder.Resolve.wildcard_effect MI _ _ z at_ len rp.staged r s' rp').mp wild with
    | mk beside walk =>
      exact wildcard_walk_adone MI hlaw A0 walk I2.toInv hz2 hn2 i32_zero_pos (fun _ => I2)
  | nxdomain staged view notHeld nx =>
    obtain ⟨-, -, hz2, I3⟩ := key staged
    exact nxdomain_adone MI hlaw I3 z at_ len hz2 ask nx

/-- The walk of `absent` up the name's ancestors: on `Done`, `ADone`. -/
theorem absent_walk_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    {z at_ len : Usize} (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) {ask : responder.Ask}
    {st : Slice U8} {labels k : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.Absent.Walk MI s rp z at_ len ask st labels k r s' rp') :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  induction w with
  | up le skip notHeld step rest ih => exact ih
  | closest le skip held found => exact closest_adone MI hlaw hI z hz (at_, len) hat _ ask found
  | none past nx => exact nxdomain_adone MI hlaw hI z at_ len hz ask nx

theorem absent_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) (ask : responder.Ask)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  cases (DnsEffect.Responder.Resolve.absent_effect MI s rp z at_ len ask r s' rp').mp h with
  | mk view count walk => exact absent_walk_adone MI hlaw hI hz hat walk

theorem node_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  cases (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len r s' rp').mp h with
  | cname beside wanted view first add read => exact fun h => by cases h
  | cnameFull beside wanted view first add => exact fun h => by cases h
  | noCname beside wanted view first walk =>
    exact node_walk_adone MI hlaw A0 walk hI.toInv hz i32_zero_pos (fun _ => hI)
  | data beside notWanted walk =>
    exact node_walk_adone MI hlaw A0 walk hI.toInv hz i32_zero_pos (fun _ => hI)

/-- The walk of `referral` over the zone rows and its tail: every NS RR of
the authority section has its target's addresses in the reply after it. -/
theorem referral_walk_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} (hRC : RC held sig A)
    {z owner : Usize} {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {i : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.Referral.Walk MI z owner s rp i r s' rp') :
    DnsResponderLookupNegative.AInv MI config held ph A s rp → rank ph ≤ rank .Authority →
      r = .Ok () → ∀ L, Built MI s' rp' L → ∀ x ∈ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
        AddrAt held L x nm six := by
  induction w generalizing ph with
  | pass cut step rest ih => exact ih
  | @added s s1 s' rp rp1 rp' i i1 d row res cut add step rest ih =>
    intro hI hph
    have hi : i.val < s.records_len.val := by cases cut; assumption
    have _hadd := DnsResponderLookupNegative.add_ainv MI hlaw hI .Authority hph
      (by simp [rank]) i .Own [] hi (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) add
    obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
    exact ih I1 le_rfl
  | full cut add => exact fun _ _ h => by cases h
  | glueFull past stop_ glue => exact fun _ _ h => by cases h
  | tail past stop_ glue others =>
    intro hI hph
    exact referral_glue_addrs MI hlaw hI hRC (by cases ph <;> simp_all [rank]) _ _ rfl stop_ glue others

/-- `referral`: every NS RR of the authority section has its target's
addresses in the reply after it. -/
theorem referral_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (hRC : RC held sig A)
    (hph : rank ph ≤ rank .Authority) (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    r = .Ok () → ∀ L, Built MI s' rp' L → ∀ x ∈ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
      AddrAt held L x nm six := by
  cases (DnsEffect.Responder.Resolve.referral_effect MI s rp z cut r s' rp').mp h with
  | mk read walk =>
    exact referral_walk_addrs MI hlaw hRC walk (hI.head responder.write.NOERROR rp.aa rp.blocked) hph

end AWalk

end DnsResponderLookupSets

import DnsEngine.Effect.Responder.Resolve.Node
import DnsEngine.Effect.Responder.Resolve.Wildcard
import DnsEngine.Effect.Responder.Resolve.Nxdomain
import DnsEngine.Effect.Responder.Resolve.Closest
import DnsEngine.Effect.Responder.Resolve.Absent
import DnsEngine.Effect.Responder.Resolve.Outside
import DnsEngine.Lemmas.Responder.Lookup.Tail.Base
import DnsEngine.Lemmas.Responder.Lookup.Absent.Base

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupRRSets (AnSep anSep_add rrset_in_reply_false)
open DnsResponderLookupReferral (RefAddr)

namespace DnsResponderLookupTail
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-! ## The walk's branches

The lemmas below follow `DnsResponderLookupBuilt`'s (the node walk to
`absent_inv`) step by step; a completed answer ends with a `Fin` reply. -/

theorem added_count {added a1 : I32} (hpos : 0 ≤ added.val) (h : a1.val = added.val + 1) :
    (a1 = 0#i32 → False) ∧ 0 ≤ a1.val := by
  refine ⟨fun h0 => ?_, by omega⟩
  subst h0
  have h00 : (0#i32 : I32).val = 0 := rfl
  omega

/-- The end of a name's walk: `negative` with nothing added, else
`additional`. -/
theorem neg_end_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A) (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    DnsEffect.Responder.Resolve.doneOr r = .Ok .Done → Fin MI s' rp' A held := by
  cases r with
  | Ok u => exact fun _ => ((negative_fin MI hlaw hI hA z hz rcode h).2 rfl).1
  | Err e => exact fun h => by cases h

theorem addl_end_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (A : List Dns.RR) {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    DnsEffect.Responder.Resolve.doneOr r = .Ok .Done → Fin MI s' rp' A held := by
  cases r with
  | Ok u => exact fun _ => (additional_fin MI hlaw hI (A := A) h).2 rfl
  | Err e => exact fun h => by cases h

theorem node_walk_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool) (A : List Dns.RR) :
    ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      Inv MI config held .Answer s rp → (added = 0#i32 → AnIs MI s rp A) →
      0 ≤ added.val → z.val < s.zones_len.val →
      DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i r s' rp' →
      (r = .Ok .Done → Fin MI s' rp' A held) := by
  intro s rp added i r s' rp' hI hA0 hpos hz w
  induction w with
  | pass cell step rest ih => exact ih hI hA0 hpos hz
  | @put s s1 s' rp rp1 rp' added added1 i i1 row res cell put count step rest ih =>
    cases cell with
    | taken lt read selects taken octets view owner =>
      obtain ⟨ha1z, ha1p⟩ := added_count hpos count
      cases put with
    | add isFresh add =>
      have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] lt
        (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) add
      have hm1 := _hadd.moves
      have hzl : s1.zones_len = s.zones_len := DnsResponderLookupBuilt.Keeps.zones_len hm1.keeps
      exact ih (_hadd.on_ok _ rfl).1 (fun h0 => (ha1z h0).elim) ha1p (by rw [hzl]; exact hz)
    | once notFresh once =>
      obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i lt once
      have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec once
      have hzl : s1.zones_len = s.zones_len := DnsResponderLookupBuilt.Keeps.zones_len hmv.keeps
      exact ih (hadd rfl) (fun h0 => (ha1z h0).elim) ha1p (by rw [hzl]; exact hz)
  | full cell put => exact fun h => by cases h
  | nodata past neg => exact neg_end_fin MI hlaw hI (hA0 rfl) z hz _ neg
  | answered past some addl => exact addl_end_fin MI hlaw hI A addl

theorem node_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → Fin MI s' rp' A held) := by
  cases (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len r s' rp').mp h with
  | cname beside wanted view first add read => exact fun h => by cases h
  | cnameFull beside wanted view first add => exact fun h => by cases h
  | noCname beside wanted view first walk =>
    exact node_walk_fin MI hlaw z at_ _ _ A s rp 0#i32 0#usize r s' rp' hI (fun _ => hA) (by decide) hz walk
  | data beside notWanted walk =>
    exact node_walk_fin MI hlaw z at_ _ _ A s rp 0#i32 0#usize r s' rp' hI (fun _ => hA) (by decide) hz walk

theorem wildcard_walk_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype : U16) (cname : Bool)
    (A : List Dns.RR) :
    ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      Inv MI config held .Answer s rp → (added = 0#i32 → AnIs MI s rp A) →
      0 ≤ added.val → z.val < s.zones_len.val →
      NameIn MI s rp at_ len → (∀ a l, next = some (a, l) → NameIn MI s rp a l) →
      DnsEffect.Responder.Resolve.Wildcard.Walk MI z at_ len star qtype cname s rp next added i r s' rp' →
      (r = .Ok .Done → Fin MI s' rp' A held) := by
  intro s rp next added i r s' rp' hI hA0 hpos hz hat hnext w
  induction w with
  | pass cell step rest ih => exact ih hI hA0 hpos hz hat hnext
  | @added s s1 s' rp rp1 rp' next added added1 i i1 d row res cell add count step rest ih =>
    cases cell with
    | taken lt read selects taken octets view owner =>
      obtain ⟨ha1z, ha1p⟩ := added_count hpos count
      obtain ⟨hil2, -, hrec, -⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) i lt
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨m, hown⟩ := nameIn_owner hat
      have _hadd := add_inv MI hlaw hI .Answer le_rfl i _ m lt hown (addrRow_low _ (by simp [rank])) add
      have hm1 := _hadd.moves
      have hzl : s1.zones_len = s.zones_len := DnsResponderLookupBuilt.Keeps.zones_len hm1.keeps
      obtain ⟨hil, y, hok⟩ := add_ok _hadd d rfl
      have I1 := hok.inv; have hy := hok.rr; have hdl := hok.staged; have hat1 := hok.data
      refine ih I1 (fun h0 => (ha1z h0).elim) ha1p (by rw [hzl]; exact hz) (hat.moves hm1 hlaw) ?_
      intro a l hal
      unfold DnsEffect.Responder.Resolve.nextOf at hal
      split at hal
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact cname_next MI hlaw hI.good i d hil lt y hy hc.1.1 hdl hat1
      · exact (hnext a l hal).moves hm1 hlaw
  | full cell add => exact fun h => by cases h
  | follow past => exact fun h => by cases h
  | nodata past neg => exact neg_end_fin MI hlaw hI (hA0 rfl) z hz _ neg
  | answered past some addl => exact addl_end_fin MI hlaw hI A addl

theorem nxdomain_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → Fin MI s' rp' A held) := by
  cases (DnsEffect.Responder.Resolve.nxdomain_effect MI s rp z at_ len ask r s' rp').mp h with
  | blocked view isBlocked neg =>
    exact neg_end_fin MI hlaw (hI.head rp.rcode rp.aa true) (hA.head rp.rcode rp.aa true) z hz _ neg
  | missing view notBlocked asks => exact fun h => by cases h
  | negative view notBlocked never neg => exact neg_end_fin MI hlaw hI hA z hz _ neg

/-- No octets staged: the reply as it was. -/
theorem keep_case (rp : responder.write.Reply) :
    ((none : Option Usize) = none ∧ rp = rp) ∨
      ∃ i : Usize, (none : Option Usize) = some rp.staged ∧ rp = { rp with staged := i } := Or.inl ⟨rfl, rfl⟩

/-- Staging octets keeps the answer section. -/
theorem anIs_staged {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {A : List Dns.RR} (hI : Inv MI config held ph s rp) (hA : AnIs MI s rp A) {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ a, o = some a → ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    AnIs MI s' rp' A := by
  obtain ⟨L, hr⟩ := hI.rows
  have hb := hr.built
  have hle' : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length := by
    intro st hst
    obtain ⟨t, -, hc⟩ := hshape
    rcases hc with ⟨-, hrp⟩ | ⟨i, ho, -⟩
    · rw [hrp]
      obtain ⟨st0, rows, _hba⟩ := hb
      have hst' := _hba.stage_ref; have hstg := _hba.staged_le
      rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
    · exact hle _ ho st hst
  have hb' := DnsResponderLookupAbsent.built_staged hb hshape hm hle'
  intro L' hb''
  rw [← DnsResponderLookupNegative.built_unique hb' hb'']
  exact hA L hb

/-- What staging a wildcard's name below the closest encloser keeps: the
invariant, the answer section, the name and the zone, and the server is the
one before with another stage. -/
structure Restaged (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held A : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (s2 : responder.Server M Z R B O S X) (rp2 : responder.write.Reply) (z at_ len : Usize) : Prop where
  inv : Inv MI config held .Answer s2 rp2
  anIs : AnIs MI s2 rp2 A
  named : NameIn MI s2 rp2 at_ len
  zone : z.val < s2.zones_len.val
  back : ∃ t2, s2 = { s with arenas := { s.arenas with stage := t2 } } ∧
    ({ rp2 with staged := rp.staged } : responder.write.Reply) = rp ∧
    Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t2 } } { rp with staged := rp.staged }

/-- `closest`: the wildcard below the closest encloser, or NXDOMAIN. -/
theorem closest_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z : Usize) (hz : z.val < s.zones_len.val) (nm : Usize × Usize) (hn : NameIn MI s rp nm.1 nm.2)
    (ancestor : Usize) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    (r = .Ok .Done → Fin MI s' rp' A held) := by
  obtain ⟨at_, len⟩ := nm
  have run := (DnsEffect.Responder.Resolve.closest_effect MI s rp z at_ len ancestor ask r s' rp').mp h
  -- what staging the wildcard's name keeps, whichever way the name test goes
  have staged : ∀ {s2 rp2}, DnsEffect.Responder.Resolve.Closest.Staged MI s rp ancestor true s2 rp2 →
      Restaged MI config held A s rp s2 rp2 z at_ len := by
    intro s2 rp2 hst
    cases hst with
    | staged view nameEnd rest_ h1 h2 =>
      obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
      obtain ⟨hm1, ho1, -⟩ := stage_len_moves MI hlaw s rp _ _ _ rp.staged.val le_rfl Ls hLs h1
      have hsh1 := stage_shape MI hlaw s rp _ _ _ h1
      have I1 := inv_staged hlaw hI hsh1 hm1 (fun a ha => stage_le hLs (by rw [(ho1 a ha).2.1]; exact (ho1 a ha).2.2))
      have hA1 := anIs_staged hI hA hsh1 hm1 (fun a ha => stage_le hLs (by rw [(ho1 a ha).2.1]; exact (ho1 a ha).2.2))
      have hL1 := hm1.keeps.stageLen hLs hlaw
      obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw _ _ _ _ _ le_rfl Ls hL1 h2
      have hsh2 := stage_again_shape MI hlaw _ _ _ _ h2
      have I2 := inv_staged hlaw I1 hsh2 hm2 (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
      have hA2 := anIs_staged I1 hA1 hsh2 hm2 (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
      have hn2 := (hn.moves hm1 hlaw).moves hm2 hlaw
      have hm12 := hm1.trans (moves_mono hm2 hm1.staged)
      have hz2 : z.val < s2.zones_len.val := by
        rw [DnsResponderLookupBuilt.Keeps.zones_len hm12.keeps]; exact hz
      obtain ⟨t1, hs1, hc1⟩ := hsh1
      obtain ⟨t2, hs2, hc2⟩ := hsh2
      have e : ({ rp2 with staged := rp.staged } : responder.write.Reply) = rp := by
        rcases hc1 with ⟨-, e1⟩ | ⟨i1, -, e1⟩ <;> rcases hc2 with ⟨-, e2⟩ | ⟨i2, -, e2⟩ <;>
          rw [e2, e1]
      have es : s2 = { s with arenas := { s.arenas with stage := t2 } } := by rw [hs2, hs1]
      refine { inv := I2, anIs := hA2, named := hn2, zone := hz2, back := ⟨t2, es, e, ?_⟩ }
      rw [← es]; exact {
        keeps := hm12.keeps,
        staged := le_rfl,
        qname_len := rfl,
        echo := rfl,
        qtype := rfl,
        qclass := rfl,
        opt := rfl,
        room := hm12.keeps.room (le_refl _) }
  cases run with
  | full stg => exact fun h => by cases h
  | wildcard stg view held wild =>
    have I2 := (staged stg).inv; have hA2 := (staged stg).anIs
    have hn2 := (staged stg).named; have hz2 := (staged stg).zone
    cases (DnsEffect.Responder.Resolve.wildcard_effect MI _ _ z at_ len rp.staged r s' rp').mp wild with
    | mk beside walk =>
      exact wildcard_walk_fin MI hlaw z at_ len rp.staged _ _ A _ _ none 0#i32 0#usize r s' rp'
        I2 (fun _ => hA2) (by decide) hz2 hn2 (fun _ _ h => by cases h) walk
  | nxdomain stg view notHeld nx =>
    have hz2 := (staged stg).zone
    obtain ⟨t2, es, e, hm2'⟩ := (staged stg).back
    rw [e] at nx
    have I3 := inv_restage hlaw hI t2 rp.staged hm2' (fun st hst => by
      obtain ⟨L, hr⟩ := hI.rows
      obtain ⟨st0, rows, _hba⟩ := hr.built
      have hst' := _hba.stage_ref; have hstg := _hba.staged_le
      rw [hst, ok.injEq] at hst'; subst hst'; exact hstg)
    have hA3 : AnIs MI { s with arenas := { s.arenas with stage := t2 } } rp A :=
      anIs_staged hI hA ⟨t2, rfl, keep_case rp⟩ hm2' (fun a ha => by cases ha)
    rw [← es] at I3 hA3
    exact nxdomain_fin MI hlaw I3 hA3 z at_ len hz2 ask nx

theorem absent_walk_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (stage : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) (A : List Dns.RR) :
    ∀ (rp : responder.write.Reply) (j : Usize) r s' rp',
      Inv MI config held .Answer s rp → AnIs MI s rp A → NameIn MI s rp at_ len →
      DnsEffect.Responder.Resolve.Absent.Walk MI s rp z at_ len ask stage labels j r s' rp' →
      (r = .Ok .Done → Fin MI s' rp' A held) := by
  intro rp j r s' rp' hI hA hat w
  induction w with
  | up le skip notHeld step rest ih => exact ih
  | closest le skip held found => exact closest_fin MI hlaw hI hA z hz (at_, len) hat _ ask found
  | none past nx => exact nxdomain_fin MI hlaw hI hA z at_ len hz ask nx

/-- `absent`: the closest encloser's wildcard, or NXDOMAIN. -/
theorem absent_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) (ask : responder.Ask)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → Fin MI s' rp' A held) := by
  cases (DnsEffect.Responder.Resolve.absent_effect MI s rp z at_ len ask r s' rp').mp h with
  | mk view count walk => exact absent_walk_fin MI hlaw s z at_ len ask _ _ hz A rp _ r s' rp' hI hA hat walk

/-- A `one_name` call that completes the answer, from a reply with nothing
past the answer section, ends in a `Fin` reply. -/
theorem one_name_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (first : Bool) (ask : responder.Ask)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    Fin MI s' rp' A held := by
  have hc := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  have hb1 : ∀ b1 : Bool, Inv MI config held .Answer s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  have hn1 : ∀ b1 : Bool, NameIn MI s { rp with aa := b1 } at_ len := fun b1 =>
    hn.head rp.rcode b1 rp.blocked
  have ha1 : ∀ b1 : Bool, AnIs MI s { rp with aa := b1 } A := fun b1 => hA.head rp.rcode b1 rp.blocked
  cases hc with
  | loop hf hfo => exact fin_answer (hI.head responder.write.SERVFAIL rp.aa rp.blocked)
  | outsideFirst hf hst hbz hout =>
    obtain ⟨rfl, run⟩ := (DnsEffect.Responder.Resolve.outside_effect MI s _ rp _ at_).mp hout
    cases run with
    | blocked view isBlocked => exact fin_answer (hI.head _ rp.aa true)
    | refused view notBlocked => exact fin_answer (hI.head _ rp.aa rp.blocked)
  | outsideLater hf hfo hst hbz => exact fin_answer hI
  | referral hfr hst hbz hz hcut hat hnds href =>
    exact referral_fin MI hlaw hI hA _ _ (cut_lt MI hcut) href rfl
  | dsNode hfr hst hbz hz hcut hat hds hnode =>
    rename_i st best z cut
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    exact node_fin MI hlaw (hb1 _) (ha1 _) z at_ len hzl (hn1 _) hnode rfl
  | node hfr hst hbz hz hcut hex hnode =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    exact node_fin MI hlaw (hb1 _) (ha1 _) z at_ len hzl (hn1 _) hnode rfl
  | ent hfr hst hbz hz hcut hex hne hneg =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    exact ((negative_fin MI hlaw (hb1 _) (ha1 _) z hzl _ hneg).2 rfl).1
  | dname hfr hst hbz hz hcut hex hne hdab hdn =>
    rename_i st best z d
    obtain ⟨m, hmv, hml, hmat⟩ := hn
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
    obtain ⟨hj, y, _hdas⟩ := dname_above_some MI hlaw hI.good z st at_ m rest hmv hrest d hdab
    have hdl := _hdas.in_records; have hk := _hdas.kind_dname
    exact fin_answer ((dname_answer_inv MI hlaw (hb1 _) d at_ len hdl
      (fun _ => hk) (hn1 _) hdn).1 rfl)
  | absent hfr hst hbz hz hcut hex hne hdab hab =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    exact absent_fin MI hlaw (hb1 _) (ha1 _) z at_ len hzl (hn1 _) ask hab rfl

end DnsResponderLookupTail

#print axioms DnsResponderLookupTail.one_name_fin

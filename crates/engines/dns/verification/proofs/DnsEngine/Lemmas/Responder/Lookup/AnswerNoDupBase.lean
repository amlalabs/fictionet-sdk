import DnsEngine.Effect.Responder.Write.Rcodes
import DnsEngine.Lemmas.Responder.Store.SpecFields
import DnsEngine.Effect.Responder.Resolve.AddOnce
import DnsEngine.Effect.Responder.Resolve.Dname
import DnsEngine.Effect.Responder.Resolve.Node
import DnsEngine.Effect.Responder.Resolve.Wildcard
import DnsEngine.Lemmas.Responder.Lookup.NoDupBase
import DnsEngine.Lemmas.Responder.Lookup.Once
import DnsEngine.Lemmas.Responder.Lookup.Sets.AWalk1
import DnsEngine.Lemmas.Responder.Lookup.Misc.Ttl
import DnsEngine.Lemmas.Responder.Lookup.Chain.Next

/-! # No two copies of one RR in the answer section (RFC 2181 5)

RFC 2181 5: "the same RR ... should not appear more than once" in a
response. `DnsResponderLookupMeets.AnswerNoDup` asks it of the answer
section of every complete answer; `done_answerNoDup` proves it.

The answer section grows name by name (`Follows`):

* `node` at a name with data: a CNAME owned by the name, which no CNAME of
  the answer is (`followed` said no); or the zone's rows at the name, in row
  order (`StoreGood.nodup`: no zone holds two copies of one RR), without
  those that an earlier name added (`add_once`).
* `dname`: the DNAME once (`add_once`), then a CNAME owned by the name.
* a wildcard's rows with the name as owner, in row order. An earlier answer
  RR owned by the name is a DNAME of a zone holding the name
  (`DnsResponderLookupMisc.old_at`); the zone a name is answered from is the
  one held zone of the CLASS containing it (`DnsResponderLookupMisc.clash`),
  where the name does not exist when a wildcard answers it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupNoDup (ND nd_snoc nodup_rows add_once_adds)
open DnsResponderLookupNegative (AInv NameIs AtSrc)

namespace DnsResponderLookupMeets

variable {M Z R B O S X : Type}

/-- No two copies of one RR in the answer section of a complete answer
(RFC 2181 5), the premise of `done_noDup`. -/
def AnswerNoDup (MI : responder.Memory M Z R B O S X) : Prop :=
  ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
    DnsResponderLookupDone.DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L →
      L.an.Pairwise (fun a b => ¬ Dns.SameRR a b)

end DnsResponderLookupMeets

namespace DnsResponderLookupAnswerNoDup


variable {M Z R B O S X : Type}

/-- Two wildcard copies with one owner are the same RR only when their rows
are (RFC 4592 3.3.1: the copy keeps TYPE, CLASS and RDATA). -/
theorem sameRR_copy {y0 y : Dns.RR} {m : Dns.Name}
    (h : Dns.SameRR { y0 with «name» := m } { y with «name» := m }) (he : Dns.Name.Equiv y0.name y.name) :
    Dns.SameRR y0 y :=
  ⟨DnsResponderLookupMisc.srs_copy h.1 he, h.2⟩

theorem noerror_ne_yx : responder.write.NOERROR ≠ responder.write.YXDOMAIN := by
  rw [DnsEffect.Responder.Write.NOERROR_eq, DnsEffect.Responder.Write.YXDOMAIN_eq]; decide

/-! ## `add_once` -/

/-- `add_once` of zone row `d` (RR `y`): nothing changes, or no RR of the
answer's first ones `earlier` is the same RR as `y` and it goes at the end
(`add_once_adds`). -/
theorem add_once_cases (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) {earlier : List Dns.RR} (first : earlier <+: A) {before : Usize}
    (length : earlier.length = before.val) (d : Usize) (hd : d.val < s.records_len.val)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add_once MI s rp before d = ok (.Ok (), s', rp')) :
    ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧
      ((s' = s ∧ rp' = rp) ∨ AInv MI config held .Answer (A ++ [y]) s' rp' ∧ ∀ x ∈ earlier, ¬ Dns.SameRR x y) := by
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hI.good.toW MI none) d hd
  refine ⟨hil, y, hrow.rr, ?_⟩
  obtain ⟨L, rows⟩ := hI.rows
  cases add_once_adds hlaw hI.good rows.built (rows.an ▸ first) length hrec hrow h with
  | present => exact .inl ⟨rfl, rfl⟩
  | added new add =>
    obtain ⟨-, -, grown⟩ := DnsResponderLookupExact.add_answer_ainv MI hlaw hI d hd add
    obtain ⟨_, _, isRow, grown, -⟩ := grown _ rfl
    exact .inr ⟨Option.some.inj (hrow.rr.symm.trans isRow) ▸ grown, new⟩

/-! ## `dname` -/

/-- `dname` past its `add_once`: YXDOMAIN with the answer count kept, or
the synthesized CNAME pushed, one answer more (RFC 6672 3.2 step 3c). -/
theorem dname_count (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (d at_ len : Usize) (hd : d.val < s.records_len.val)
    {r s' rp'} (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    ∀ st, r = .Ok st → ∃ s1 rp1, responder.resolve.Server.add_once MI s rp rp.answers d = ok (.Ok (), s1, rp1) ∧
      ((rp'.rcode = responder.write.YXDOMAIN ∧ rp'.answers = rp1.answers) ∨
        (rp'.rcode = rp1.rcode ∧ rp'.answers.val = rp1.answers.val + 1)) := by
  intro stp hstp
  have hI0 : DnsResponderLookupAbsent.AG MI config held .Answer A s rp := DnsResponderLookupAbsent.AG.of_ainv hI
  cases (DnsEffect.Responder.Resolve.dname_effect MI s rp d at_ len r s' rp').mp h with
  | onceFull once => cases hstp
  | long once shape newLen tooLong => exact ⟨_, _, once, Or.inl ⟨rfl, rfl⟩⟩
  | @short s1 s' rp1 rp' row pre t res once shape newLen fits tail =>
    obtain ⟨-, hadd1⟩ := DnsResponderLookupAbsent.ag_add_once MI hlaw hI0 d hd once
    have I1 := hadd1 rfl
    refine ⟨s1, rp1, once, ?_⟩
    cases tail with
    | againFull again => cases hstp
    | dataFull again stage => cases hstp
    | @pushed nm a3 e de s2 s3 s4 rp2 rp3 rp4 rec r4 again stage nameEnd dataEnd built push =>
      obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
      obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls1 hLs1 again
      have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ again
      have I2 := DnsResponderLookupAbsent.ag_staged I1 hsh2 hm2 (fun st0 hst0 => by
        obtain ⟨-, h2v, h2l⟩ := ho2 nm rfl; rw [hLs1 st0 hst0]; omega)
      have hr2 : rp2.answers = rp1.answers ∧ rp2.rcode = rp1.rcode := by
        obtain ⟨t, -, hc⟩ := hsh2
        rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
      obtain ⟨Ls2, hLs2⟩ := stageLen_of MI hlaw s2
      obtain ⟨hm3, ho3, -⟩ := stage_octets_moves MI hlaw s2 rp2 _ _ rp2.staged.val le_rfl Ls2 hLs2 stage
      have hsh3 := DnsResponderLookupAbsent.stage_octets_shape MI hlaw s2 rp2 _ _
        (DnsResponderLookupAbsent.ag_staged_le I2) stage
      have I3 := DnsResponderLookupAbsent.ag_staged I2 hsh3 hm3 (fun st0 hst0 => by
        obtain ⟨-, h3v, h3l⟩ := ho3 a3 rfl; rw [hLs2 st0 hst0]; omega)
      have hr3 : rp3.answers = rp2.answers ∧ rp3.rcode = rp2.rcode := by
        obtain ⟨t, -, hc⟩ := hsh3
        rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have hr4 : r4 = .Ok () := by
        cases r4 with
        | Ok u => rfl
        | Err e => simp [DnsEffect.Responder.Resolve.dnameStep] at hstp
      subst hr4
      obtain ⟨A3, hA3, -⟩ := I3
      obtain ⟨L3, hR101⟩ := hA3.rows; have hb3 := hR101.built
      obtain ⟨st3, rows3, hba3⟩ := hb3
      match push_spec MI hlaw _ _ .Answer _ rows3 hba3.sections_ref push with
      | .pushed (i := i4) (count := hi4) .. =>
      have h4a : (DnsResponderLookupBuilt.bump .Answer rp3 i4).answers.val = rp3.answers.val + 1 ∧
          (DnsResponderLookupBuilt.bump .Answer rp3 i4).rcode = rp3.rcode := ⟨hi4, rfl⟩
      refine Or.inr ⟨h4a.2.trans (hr3.2.trans hr2.2), ?_⟩
      rw [h4a.1, hr3.1, hr2.1]

/-- The answer section `dname` leaves before its CNAME (`dname_ainv`'s `A1`)
has no two copies of one RR: `add_once` adds the DNAME only when no copy of
it is there. -/
theorem dname_A1 (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (hnd : ND A) (hrc : rp.rcode ≠ responder.write.YXDOMAIN)
    (d at_ len : Usize) (hd : d.val < s.records_len.val) {stp : responder.resolve.Step}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (.Ok stp, s', rp'))
    {hil : d.val < (recordRows MI s).length} {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y)
    {A1 : List Dns.RR} (hA1 : (A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y])
    {ph : responder.resolve.Part} {x : Dns.RR}
    (hfin : (AInv MI config held ph A1 s' rp' ∧ rp'.rcode = responder.write.YXDOMAIN) ∨
      (AInv MI config held ph (A1 ++ [x]) s' rp' ∧ rp'.rcode = rp.rcode)) : ND A1 := by
  obtain ⟨s1, rp1, h1, hcnt⟩ := dname_count MI hlaw hI d at_ len hd h _ rfl
  obtain ⟨hil', y', hy', hc⟩ := add_once_cases MI hlaw hI List.prefix_rfl hI.answers d hd h1
  have e : y' = y := Option.some.inj (hy'.symm.trans hy)
  subst e
  rcases hA1 with ⟨rfl, -⟩ | rfl
  · exact hnd
  rcases hc with ⟨rfl, rfl⟩ | ⟨-, hno⟩
  · exfalso
    have hlA := hI.answers
    rcases hfin with ⟨hF, hyx⟩ | ⟨hF, hrc'⟩
    · have hlF := hF.answers
      simp only [List.length_append, List.length_singleton] at hlF
      rcases hcnt with ⟨-, ha'⟩ | ⟨hrc'', -⟩
      · rw [ha'] at hlF; omega
      · exact hrc (hrc''.symm.trans hyx)
    · have hlF := hF.answers
      simp only [List.length_append, List.length_singleton] at hlF
      rcases hcnt with ⟨hyx', -⟩ | ⟨-, ha'⟩
      · exact hrc (hrc'.symm.trans hyx')
      · omega
  · exact nd_snoc hnd hno

/-! ## `node` -/

/-- What `node`'s scan keeps: the answer section is `A0` from before the scan
and rows before `i` of zone `z`, no two copies of one RR among them. -/
def NodeK (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR) (z : Usize)
    (A0 : List Dns.RR) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Nat) : Prop :=
  ∃ Bs, AInv MI config held .Answer (A0 ++ Bs) s rp ∧ ND (A0 ++ Bs) ∧
    ∀ b ∈ Bs, ∃ j < i, ∃ hj : j < (recordRows MI s).length,
      ((recordRows MI s)[j]'hj).zone = z ∧ rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some b

theorem nodeK_skip {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {z : Usize} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i i1 : Nat}
    (h : NodeK MI config held z A0 s rp i) (hi : i ≤ i1) : NodeK MI config held z A0 s rp i1 := by
  obtain ⟨Bs, hA, hnd, hfr⟩ := h
  exact ⟨Bs, hA, hnd, fun b hb => by obtain ⟨j, hj, r⟩ := hfr b hb; exact ⟨j, by omega, r⟩⟩

/-- One row `node`'s scan adds keeps `NodeK`: `add_once` compares it with
`A0`, and the zone's rows hold different RRs (`nodup_rows`). -/
theorem nodeK_once (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z : Usize} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {before i : Usize} (length : A0.length = before.val)
    (hK : NodeK MI config held z A0 s rp i.val) (hi : i.val < s.records_len.val)
    (hcz : ∀ hil : i.val < (recordRows MI s).length, ((recordRows MI s)[i.val]'hil).zone = z)
    {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (h1 : responder.resolve.Server.add_once MI s rp before i = ok (.Ok (), s1, rp1)) :
    NodeK MI config held z A0 s1 rp1 (i.val + 1) := by
  obtain ⟨Bs, hA, hnd, hfr⟩ := id hK
  obtain ⟨hil, y, hy, ⟨rfl, rfl⟩ | ⟨I1, new⟩⟩ := add_once_cases MI hlaw hA (List.prefix_append _ _) length i hi h1
  · exact nodeK_skip hK (by omega)
  have moves := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
  obtain ⟨erows, eoct, -⟩ := DnsResponderLookupExact.keeps_rows MI moves.keeps
  refine ⟨Bs ++ [y], List.append_assoc .. ▸ I1, List.append_assoc .. ▸ nd_snoc hnd fun x hx => ?_, fun b hb => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact new x hx
    · obtain ⟨j, hj, hjl, hjz, hjx⟩ := hfr x hx
      exact nodup_rows MI hA.good hj hil (hjz.trans (hcz hil).symm) hjx hy
  · rw [erows, eoct]
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, hj, r⟩ := hfr b hb; exact ⟨j, by omega, r⟩
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨i.val, by omega, hil, hcz hil, hy⟩

private theorem doneOr_ok {r0 : core.result.Result Unit responder.resolve.Full} {st : responder.resolve.Step}
    (h : DnsEffect.Responder.Resolve.doneOr r0 = .Ok st) : r0 = .Ok () := by
  cases r0 with
  | Ok u => rfl
  | Err e => simp [DnsEffect.Responder.Resolve.doneOr] at h

/-- `node`'s walk over the zone rows (`Node.Walk`)
ends with no two copies of one RR in the answer section. -/
theorem node_walk_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z at_ : Usize} {qtype : U16} {A0 : List Dns.RR} {before : Usize}
    (length : A0.length = before.val)    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {added : I32} {i : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype before s rp added i r s' rp') :
    NodeK MI config held z A0 s rp i.val → z.val < s.zones_len.val →
      ∀ st, r = .Ok st → ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  induction w with
  | pass cell step rest ih =>
    intro hK hz
    exact ih (nodeK_skip hK (by omega)) hz
  | @put s s1 s' rp rp1 rp' added added1 i i1 row res cell put count step rest ih =>
    intro hK hz
    have moves := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec put
    refine ih (step ▸ nodeK_once MI hlaw length hK (DnsResponderLookupBuilt.node_at_lt cell) (fun hil => ?_) put)
      (by rw [DnsResponderLookupBuilt.Keeps.zones_len moves.keeps]; exact hz)
    obtain ⟨_, hA, -⟩ := hK
    cases cell with
    | taken lt read selects taken octets view owner =>
      obtain ⟨_, _, hrec, -⟩ := row_view MI hlaw (hA.good.toW MI none) i lt
      rw [hrec, ok.injEq] at read; subst read
      simp only [Bool.and_eq_true, decide_eq_true_eq] at taken
      exact taken.1
  | full cell put => exact fun _ _ st h => by cases h
  | nodata past neg =>
    intro hK hz st hst
    obtain ⟨A, hA, hnd, -⟩ := hK
    obtain ⟨-, hn1⟩ := DnsResponderLookupNegative.negative_ainv MI hlaw hA (by simp [rank]) _ hz _ neg
    obtain ⟨I1, -⟩ := hn1 (doneOr_ok hst)
    exact ⟨_, _, I1, hnd⟩
  | answered past some addl =>
    intro hK hz st hst
    obtain ⟨A, hA, hnd, -⟩ := hK
    obtain ⟨-, hn1⟩ := DnsResponderLookupNegative.additional_ainv MI hlaw hA addl
    exact ⟨_, _, hn1 (doneOr_ok hst), hnd⟩

/-- `node` at the name `m`, no CNAME of the answer section owned by `m`
(`followed` said no): no two copies of one RR in the answer section after
it. -/
theorem node_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (hnd : ND A) (z at_ len : Usize) (hz : z.val < s.zones_len.val)
    (m : Dns.Name) (hmv : m.Valid) (hm : DnsResponderLookupExact.StagedName MI s rp at_ m)
    (hnc : DnsResponderLookupMisc.NoC A m) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    ∀ st, r = .Ok st → ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  intro st hst
  obtain ⟨hnext, -⟩ := DnsResponderLookupExact.node_ainv MI hlaw hI z at_ len hz m hmv hm h
  have hK0 : NodeK MI config held z A s rp (0#usize).val :=
    ⟨[], (List.append_nil A).symm ▸ hI, (List.append_nil A).symm ▸ hnd, nofun⟩
  match (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len r s' rp').mp h with
  | .cname (d := d) (row := row) .. =>
    have hNx392 := hnext d row.data_len rfl
    obtain ⟨c, y, _, hNx392c⟩ := hNx392.cname
    have hc := hNx392c.mem
    have hyr := hNx392c.rr
    have hck := hNx392c.kind
    have hym := hNx392c.owner
    have hI1 := hNx392c.inv
    have hy5 : y.type.val = 5 := by
      rw [DnsResponderLookupChain.type_val hyr, hck, DnsResponderStore.CNAME_val]
    refine ⟨_, _, hI1, nd_snoc hnd fun x hx hsr => ?_⟩
    have heq := (DnsResponderStore.sameRRSet_iff.mp hsr.1).owner
    have htype := (DnsResponderStore.sameRRSet_iff.mp hsr.1).type
    have hx5 : x.type.val = 5 := by rw [htype]; exact hy5
    exact hnc x hx hx5 (DnsResponderStore.eqv_trans heq hym)
  | .cnameFull .. | .unheld .. => cases hst
  | .noCname (walk := walk) .. =>
    exact node_walk_nd MI hlaw hI.answers walk hK0 hz st hst
  | .data (walk := walk) .. =>
    exact node_walk_nd MI hlaw hI.answers walk hK0 hz st hst

/-! ## The wildcard -/

section Wild

open DnsResponderLookupNegative

/-- What the wildcard's scan keeps before row `i`: the answer section is
`A0` and copies, with the name `m` as owner, of rows before `i` of zone `z`
at the wildcard's name `src`, no two copies of one RR among them. -/
def WildK (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR) (z : Usize)
    (src m : Dns.Name) (A0 : List Dns.RR) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (i : Nat) : Prop :=
  ∃ N, AInv MI config held .Answer (A0 ++ N) s rp ∧ ND (A0 ++ N) ∧
    ∀ x ∈ N, ∃ j < i, ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧ ((recordRows MI s)[j]'hj).zone = z ∧
      Dns.Name.Equiv y.name src ∧ x = { y with «name» := m }

/-- No RR of `A0` is the same RR as a copy of a row of zone `z` with the
name `m` as owner. -/
def Apart (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (m : Dns.Name) (A0 : List Dns.RR) : Prop :=
  ∀ a ∈ A0, ∀ j (hj : j < (recordRows MI s).length) y,
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y → ((recordRows MI s)[j]'hj).zone = z →
    ¬ Dns.SameRR a { y with «name» := m }

theorem apart_keeps {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (hk : Keeps MI k s s') {z : Usize} {m : Dns.Name} {A0 : List Dns.RR} (h : Apart MI s z m A0) :
    Apart MI s' z m A0 := by
  obtain ⟨t, t2, hkeep9⟩ := hk; obtain rfl := hkeep9.eq; exact h

theorem wildK_skip {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {z : Usize} {src m : Dns.Name} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {i i1 : Nat} (h : WildK MI config held z src m A0 s rp i) (hi : i ≤ i1) :
    WildK MI config held z src m A0 s rp i1 := by
  obtain ⟨N, hA, hnd, hN⟩ := h
  exact ⟨N, hA, hnd, fun x hx => by obtain ⟨j, hj, r⟩ := hN x hx; exact ⟨j, by omega, r⟩⟩

/-- The walk of `wildcard` over the zone rows: the rows of zone `z` at the
wildcard's name `src`, copied with the name `m` as owner (RFC 4592 3.3.1),
each once and in row order, so no two copies of one RR when none of them is
a copy of an RR of `A0` (`Apart`). -/
theorem wildcard_walk_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z at_ len star : Usize} {qtype wanted : U16} {cname : Bool}
    (m src : Dns.Name) (A0 : List Dns.RR) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {next : Option (Usize × Usize)} {added : I32} {i : Usize} {r s' rp'}
    (w : DnsEffect.Responder.Resolve.Wildcard.Walk MI z at_ len star qtype wanted cname s rp next added i r s' rp') :
    z.val < s.zones_len.val → NameIs MI s rp at_ len m →
      (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) star.val src.flat) → src.Valid →
      Apart MI s z m A0 → WildK MI config held z src m A0 s rp i.val →
      ∀ st, r = .Ok st → ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  induction w with
  | pass cell step rest ih =>
    intro hz hat hstar hsv hap hK
    exact ih hz hat hstar hsv hap (wildK_skip hK (by omega))
  | @added s s1 s' rp rp1 rp' next added added1 i i1 d row res cell add count step rest ih =>
    intro hz hat hstar hsv hap hK
    obtain ⟨N, hA, hnd, hN⟩ := hK
    have hgw := hA.good.toW MI none
    cases cell with
    | taken lt read selects taken octets view owner =>
      obtain ⟨hil2, y, hrec, hy⟩ := DnsResponderStore.row_view MI hlaw hgw i lt
      rw [hrec, ok.injEq] at read; subst read
      have hzr : ((recordRows MI s)[i.val]'hil2).zone = z := by
        simp only [DnsEffect.Responder.Resolve.takesB, Bool.and_eq_true, decide_eq_true_eq] at taken
        exact taken.1
      obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      rw [hoc', ok.injEq] at octets; subst octets
      obtain ⟨tail, hrest⟩ := drop_of_at (hstar _ view)
      obtain ⟨b1, hb1, hb1v⟩ := DnsEngineNames.zones_same_name_rfc oc' _ _ star y.name src _ _
        hy.owner.1 hsv (DnsResponderStore.drop_of_nameAt oc' hov hy.owner) hrest
      rw [hb1, ok.injEq] at owner; subst owner
      have hyeq : Dns.Name.Equiv y.name src := hb1v.mp rfl
      have hmm' : ∀ a l, responder.resolve.Owner.Staged at_ len = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
          ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
            Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat := by
        intro a l he
        simp only [responder.resolve.Owner.Staged.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hat
      have _hadd := add_inv MI hlaw hA.toInv .Answer le_rfl i _ m lt hmm'
        (addrRow_low _ (by simp [rank])) add
      have hm1 := _hadd.moves
      have _hs7 := hA; have g := _hs7.good; obtain ⟨L, hR201⟩ := _hs7.rows; have hb := hR201.built; have hf := hR201.allFrom; have ho := hR201.isOpen; have ha := hR201.an
      have hAB1 := add_built MI hlaw g rp L .Answer i _ m lt hb ho hmm' add
      have e1 := hAB1.rcode; have e2 := hAB1.aa; have hbadd := hAB1.on_ok
      obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
      obtain ⟨hil3, y'', hAA2⟩ := hbadd _ rfl; have hy'' := hAA2.rr; have hb1' := hAA2.built
      rw [hy.rr, Option.some.injEq] at hy''; subst hy''
      have hk1 := hm1.keeps
      obtain ⟨erows, eoct, erl, ezl⟩ := DnsResponderLookupExact.keeps_rows MI hk1
      have AI1 : AInv MI config held .Answer (A0 ++ (N ++ [{ y with «name» := m }])) s1 rp1 := by
        have _hs4 := I1; have g1 := _hs4.good; have d1 := _hs4.data
        obtain ⟨L1, hR301⟩ := _hs4.rows; have hb1 := hR301.built; have hf1 := hR301.allFrom; have ho1 := hR301.isOpen
        have e := built_unique hb1 hb1'
        subst e
        refine {
          good := g1,
          data := d1,
          rows := ⟨_, { built := hb1, allFrom := hf1, isOpen := ho1, an := ?_ }⟩ }
        show L.an ++ [{ y with «name» := m }] = A0 ++ (N ++ [{ y with «name» := m }])
        rw [ha, List.append_assoc]
      have hnd1 : ND (A0 ++ (N ++ [{ y with «name» := m }])) := by
        rw [← List.append_assoc]
        refine nd_snoc hnd fun x hx hsr => ?_
        rcases List.mem_append.mp hx with hx | hx
        · exact hap x hx i.val hil2 y hy.rr hzr hsr
        · obtain ⟨j, hj, hjl, _hr2⟩ := hN x hx; obtain ⟨y0, hy0, hz0, _hr3⟩ := _hr2
          obtain ⟨he0, rfl⟩ := _hr3
          exact nodup_rows MI g hj hil2 (by rw [hz0, hzr]) hy0 hy.rr
            (sameRR_copy hsr (DnsResponderStore.eqv_trans he0 (DnsResponderStore.eqv_symm hyeq)))
      refine ih (by rw [ezl]; exact hz) (hat.moves hm1 hlaw) (fun st' hst'' => ?_) hsv (apart_keeps hk1 hap)
        ⟨N ++ [{ y with «name» := m }], AI1, hnd1, fun x hx => ?_⟩
      · obtain ⟨st0, _, hLw9⟩ := hlaw.stage s.arenas.stage; have hst0 := hLw9.as_ref
        obtain ⟨st'', h'', -, htk⟩ := hm1.keeps.stage hst0
        rw [hst'', ok.injEq] at h''; subst h''
        have h1' := hstar st0 hst0
        rw [← htk] at h1'
        exact at_take_mono hm1.staged h1'
      · rw [erows, eoct]
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨j, hj, r⟩ := hN x hx; exact ⟨j, by omega, r⟩
        · rw [List.mem_singleton] at hx; subst hx
          exact ⟨i.val, by omega, hil2, Exists.intro y ⟨hy.rr, hzr, hyeq, rfl⟩⟩
  | full cell add => exact fun _ _ _ _ _ _ st h => by cases h
  | follow past =>
    intro hz hat hstar hsv hap hK
    obtain ⟨N, hA, hnd, -⟩ := hK
    exact fun _ _ => ⟨_, _, hA, hnd⟩
  | nodata past neg =>
    intro hz hat hstar hsv hap hK st hst
    obtain ⟨N, hA, hnd, -⟩ := hK
    obtain ⟨-, hn1⟩ := negative_ainv MI hlaw hA (by simp [rank]) _ hz _ neg
    obtain ⟨I1, -⟩ := hn1 (doneOr_ok hst)
    exact ⟨_, _, I1, hnd⟩
  | answered past some addl =>
    intro hz hat hstar hsv hap hK st hst
    obtain ⟨N, hA, hnd, -⟩ := hK
    obtain ⟨-, hn1⟩ := additional_ainv MI hlaw hA addl
    exact ⟨_, _, hn1 (doneOr_ok hst), hnd⟩

end Wild

end DnsResponderLookupAnswerNoDup

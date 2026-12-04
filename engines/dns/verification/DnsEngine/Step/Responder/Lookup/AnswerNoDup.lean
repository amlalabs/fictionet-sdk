import DnsEngine.Lemmas.Responder.Lookup.NoDup
import DnsEngine.Step.Responder.Lookup.Aa
import DnsEngine.Step.Responder.Lookup.AbsentDone

/-! # No two copies of one RR in the answer section (RFC 2181 5)

RFC 2181 5: "the same RR ... should not appear more than once" in a
response. `DnsResponderLookupMeets.AnswerNoDup` asks it of the answer
section of every complete answer; `done_answerNoDup` proves it.

The answer section grows name by name (`Follows`):

* `node` at a name with data: a CNAME owned by the name, which no CNAME of
  the answer is (`followed` said no); or the zone's rows at the name, in row
  order on an empty answer (`StoreGood.nodup`: no zone holds two copies of
  one RR), each once otherwise (`add_once`).
* `dname`: the DNAME once (`add_once`), then a CNAME owned by the name.
* a wildcard's rows with the name as owner, in row order. An earlier answer
  RR owned by the name is a DNAME of a zone holding the name
  (`DnsResponderLookupMisc.old_at`); the zone a name is answered from is the
  one held zone of the CLASS containing it (`DnsResponderLookupMisc.clash`),
  where the name does not exist when a wildcard answers it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupNoDup (ND nd_snoc nodup_rows)
open DnsResponderLookupNegative (AInv NameIs AtSrc)

namespace DnsResponderLookupMeets

variable {M Z R B O S X : Type}

/-- No two copies of one RR in the answer section of a complete answer
(RFC 2181 5), the premise of `done_noDup`. -/
def AnswerNoDup (MI : responder.Memory M Z R B O S X) : Prop :=
  ∀ {config s query ask m q Q asked t len1 s1 self1 rp1 L},
    DnsResponderLookupContent.DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L →
      L.an.Pairwise (fun a b => ¬ Dns.SameRR a b)

end DnsResponderLookupMeets

namespace DnsResponderLookupAnswerNoDup

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-! ## Lists and counts -/

theorem ainv_len {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held ph A s rp) : A.length = rp.answers.val := by
  obtain ⟨-, -, L, ⟨st, rows, -, -, -, hA, -⟩, -, -, ha⟩ := h
  rw [← ha]; exact hA

/-- Two wildcard copies with one owner are the same RR only when their rows
are (RFC 4592 3.3.1: the copy keeps TYPE, CLASS and RDATA). -/
theorem sameRR_copy {y0 y : Dns.RR} {m : Dns.Name}
    (h : Dns.SameRR { y0 with «name» := m } { y with «name» := m }) (he : Dns.Name.Equiv y0.name y.name) :
    Dns.SameRR y0 y :=
  ⟨DnsResponderLookupMisc.srs_copy h.1 he, h.2⟩

theorem noerror_ne_yx : responder.write.NOERROR ≠ responder.write.YXDOMAIN := by
  unfold responder.write.NOERROR responder.write.YXDOMAIN; decide

/-! ## `add_once` -/

/-- `add_once` of zone row `d` (RR `y`): nothing changes, or no RR of the
answer section is the same RR as `y` (`same_as_row` said no to each). -/
theorem add_once_cases (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (d : Usize) (hd : d.val < s.records_len.val)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add_once MI s rp d = ok (.Ok (), s', rp')) :
    ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧
      ((s' = s ∧ rp' = rp) ∨ ∀ x ∈ A, ¬ Dns.SameRR x y) := by
  have hg := hI.good
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) d hd
  refine ⟨hil, y, hrow.rr, ?_⟩
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, hrow', h⟩ := bind_eq_ok h
  rw [hrec, ok.injEq] at hrow'; subst hrow'
  obtain ⟨-, -, L, hb, -, -, ha⟩ := hI
  obtain ⟨st, rows, hst, hrows, hstg, hA, -, -, -, hcnt, fA, -, -, -⟩ := hb
  have H : ∀ k (n : Usize) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply),
      rp.answers.val - n.val ≤ k →
      responder.resolve.Server.add_once_loop MI s rp d ((recordRows MI s)[d.val]'hil) n = ok (.Ok (), s', rp') →
      (s' = s ∧ rp' = rp) ∨ ∀ j, n.val ≤ j → ∀ (hj : j < rows.val.length), j < rp.answers.val →
        responder.resolve.Server.same_as_row MI s (rows.val[j]'hj) ((recordRows MI s)[d.val]'hil) = ok false := by
    intro k
    induction k with
    | zero =>
      intro n s' rp' hn h
      right
      intro j hj1 hj hj2
      omega
    | succ k ih =>
      intro n s' rp' hn h
      rw [responder.resolve.Server.add_once_loop] at h
      split at h
      · rename_i hlt
        have hnl : n.val < rp.answers.val := by simpa using hlt
        have hnr : n.val < rows.length := by have := optN_le rp; omega
        obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
        rw [row_spec MI s rows hrows n hnr, ok.injEq] at hr0; subst hr0
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, rfl⟩ := h
          exact Or.inl ⟨rfl, rfl⟩
        · rename_i hbf
          obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have hn1v := add_one_val hn1
          rcases ih n1 s' rp' (by omega) h with h1 | h1
          · exact Or.inl h1
          · right
            intro j hj1 hj hj2
            by_cases hjn : j = n.val
            · subst hjn
              have hbf' : b = false := by revert hbf; cases b <;> simp
              rw [hbf'] at hb
              exact hb
            · exact h1 j (by omega) hj hj2
      · rename_i hlt
        right
        intro j hj1 hj hj2
        have : rp.answers.val ≤ n.val := by simpa using hlt
        omega
  rcases H _ 0#usize s' rp' le_rfl h with h1 | h1
  · exact Or.inl h1
  · right
    intro x hx hsr
    rw [← ha] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjA : j < rp.answers.val := by rw [← hA]; exact hj
    have hjr : j < rows.val.length := by
      have := optN_le rp
      have : rows.length = rows.val.length := rfl
      omega
    have hsl : j < (rows.val.slice 0 rp.answers.val).length := by
      rw [List.slice_length]; simp [Slice.length] at hjr ⊢; omega
    have hrf := DnsResponderLookupExact.forall₂_getElem fA j hsl hj
    have e : (rows.val.slice 0 rp.answers.val)[j]'hsl = rows.val[j]'hjr := by simp [List.slice]
    rw [e] at hrf
    exact DnsResponderLookupSets.same_as_row_false MI hlaw hg hst hrf hrow (h1 j (Nat.zero_le _) hjr hjA) hsr

/-- `add_once` keeps no two copies of one RR in the answer section. -/
theorem add_once_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (hnd : ND A) (d : Usize) (hd : d.val < s.records_len.val)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add_once MI s rp d = ok (.Ok (), s', rp')) :
    ∃ A', AInv MI config held .Answer A' s' rp' ∧ ND A' := by
  obtain ⟨-, -, hadd⟩ := DnsResponderLookupExact.add_once_ainv MI hlaw hI d hd h
  obtain ⟨hil, y, hy, hc⟩ := hadd rfl
  obtain ⟨hil', y', hy', hc'⟩ := add_once_cases MI hlaw hI d hd h
  have e : y' = y := Option.some.inj (hy'.symm.trans hy)
  subst e
  rcases hc with ⟨I1, -⟩ | I1
  · exact ⟨A, I1, hnd⟩
  · rcases hc' with ⟨rfl, rfl⟩ | hno
    · exfalso
      have e := congrArg List.length (DnsResponderLookupSets.ainv_eq hI I1)
      simp only [List.length_append, List.length_singleton] at e
      omega
    · exact ⟨_, I1, nd_snoc hnd hno⟩

/-! ## `dname` -/

/-- `dname` past its `add_once`: YXDOMAIN with the answer count kept, or
the synthesized CNAME pushed, one answer more (RFC 6672 3.2 step 3c). -/
theorem dname_count (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (d at_ len : Usize) (hd : d.val < s.records_len.val)
    {r s' rp'} (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    ∀ st, r = .Ok st → ∃ s1 rp1, responder.resolve.Server.add_once MI s rp d = ok (.Ok (), s1, rp1) ∧
      ((rp'.rcode = responder.write.YXDOMAIN ∧ rp'.answers = rp1.answers) ∨
        (rp'.rcode = rp1.rcode ∧ rp'.answers.val = rp1.answers.val + 1)) := by
  intro stp hstp
  have hI0 : DnsResponderLookupAbsent.AG MI config held .Answer A s rp := DnsResponderLookupAbsent.AG.of_ainv hI
  unfold responder.resolve.Server.dname at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨-, hadd1⟩ := DnsResponderLookupAbsent.ag_add_once MI hlaw hI0 d hd h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    cases hstp
  have hr1 := branch_cont hcf
  have I1 := hadd1 hr1
  rw [hr1] at h1
  refine ⟨s1, rp1, h1, ?_⟩
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  obtain ⟨st1, -, h⟩ := bind_eq_ok h
  obtain ⟨oc, -, h⟩ := bind_eq_ok h
  obtain ⟨above, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨pre, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
  obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hstp
  rename_i nm
  obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls1 hLs1 h2
  have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ h2
  have I2 := DnsResponderLookupAbsent.ag_staged I1 hsh2 hm2 (fun st0 hst0 => by
    obtain ⟨-, h2v, h2l⟩ := ho2 nm rfl; rw [hLs1 st0 hst0]; omega)
  have hr2 : rp2.answers = rp1.answers ∧ rp2.rcode = rp1.rcode := by
    obtain ⟨t, -, hc⟩ := hsh2
    rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
  obtain ⟨Ls2, hLs2⟩ := stageLen_of MI hlaw s2
  obtain ⟨⟨o3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hm3, ho3, -⟩ := stage_octets_moves MI hlaw s2 rp2 _ _ rp2.staged.val le_rfl Ls2 hLs2 h3
  have hsh3 := DnsResponderLookupAbsent.stage_octets_shape MI hlaw s2 rp2 _ _
    (DnsResponderLookupAbsent.ag_staged_le I2) h3
  rcases o3 with _ | a3
  · simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hstp
  try simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  have I3 := DnsResponderLookupAbsent.ag_staged I2 hsh3 hm3 (fun st0 hst0 => by
    obtain ⟨-, h3v, h3l⟩ := ho3 a3 rfl; rw [hLs2 st0 hst0]; omega)
  have hr3 : rp3.answers = rp2.answers ∧ rp3.rcode = rp2.rcode := by
    obtain ⟨t, -, hc⟩ := hsh3
    rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
  obtain ⟨e4, -, h⟩ := bind_eq_ok h
  obtain ⟨e5, -, h⟩ := bind_eq_ok h
  obtain ⟨e6, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r4, s4, rp4⟩, h4, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2', h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨e, rfl⟩ := from_residual_err hr2'
    cases hstp
  rw [branch_cont hcf1] at h4
  obtain ⟨A3, ⟨-, -, L3, hb3, -, -, -⟩, -⟩ := I3
  obtain ⟨st3, rows3, -, hrows3, -⟩ := hb3
  obtain ⟨t4, -, hc4⟩ := push_spec MI hlaw _ _ .Answer _ rows3 hrows3 h4
  rcases hc4 with ⟨⟨e, he⟩, -⟩ | ⟨-, i4, hi4, hrp4, -⟩
  · cases he
  have h4a : rp4.answers.val = rp3.answers.val + 1 ∧ rp4.rcode = rp3.rcode := by
    rw [hrp4]; exact ⟨hi4, rfl⟩
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    refine Or.inr ⟨h4a.2.trans (hr3.2.trans hr2.2), ?_⟩
    rw [h4a.1, hr3.1, hr2.1]
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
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
  obtain ⟨hil', y', hy', hc⟩ := add_once_cases MI hlaw hI d hd h1
  have e : y' = y := Option.some.inj (hy'.symm.trans hy)
  subst e
  rcases hA1 with ⟨rfl, -⟩ | rfl
  · exact hnd
  rcases hc with ⟨rfl, rfl⟩ | hno
  · exfalso
    have hlA := ainv_len hI
    rcases hfin with ⟨hF, hyx⟩ | ⟨hF, hrc'⟩
    · have hlF := ainv_len hF
      simp only [List.length_append, List.length_singleton] at hlF
      rcases hcnt with ⟨-, ha'⟩ | ⟨hrc'', -⟩
      · rw [ha'] at hlF; omega
      · exact hrc (hrc''.symm.trans hyx)
    · have hlF := ainv_len hF
      simp only [List.length_append, List.length_singleton] at hlF
      rcases hcnt with ⟨hyx', -⟩ | ⟨-, ha'⟩
      · exact hrc (hrc'.symm.trans hyx')
      · omega
  · exact nd_snoc hnd hno

/-! ## `node` -/

/-- What `node`'s scan keeps: no two copies of one RR in the answer section,
and on a scan that started on an empty answer (`fresh`), each of its RRs a
row of zone `z` before `i`. -/
def NodeK (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR) (z : Usize)
    (fresh : Bool) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Nat) : Prop :=
  ∃ A, AInv MI config held .Answer A s rp ∧ ND A ∧
    (fresh = true → ∀ b ∈ A, ∃ j < i, ∃ hj : j < (recordRows MI s).length,
      ((recordRows MI s)[j]'hj).zone = z ∧ rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some b)

theorem nodeK_skip {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {z : Usize} {fresh : Bool} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i i1 : Nat}
    (h : NodeK MI config held z fresh s rp i) (hi : i ≤ i1) : NodeK MI config held z fresh s rp i1 := by
  obtain ⟨A, hA, hnd, hfr⟩ := h
  exact ⟨A, hA, hnd, fun hf b hb => by obtain ⟨j, hj, r⟩ := hfr hf b hb; exact ⟨j, by omega, r⟩⟩

/-- One row `node`'s scan adds keeps `NodeK`: `add` on a fresh scan (the
zone's rows in row order, `nodup_rows`), `add_once` otherwise. -/
theorem nodeK_fresh (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z : Usize} {fresh : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize}
    (hK : NodeK MI config held z fresh s rp i.val) (hf : fresh = true) (hi : i.val < s.records_len.val)
    (hil : i.val < (recordRows MI s).length) (hcz : ((recordRows MI s)[i.val]'hil).zone = z)
    {r1 : core.result.Result Usize responder.resolve.Full} {s1 : responder.Server M Z R B O S X}
    {rp1 : responder.write.Reply}
    (h1 : responder.resolve.Server.add MI s rp .Answer i .Own = ok (r1, s1, rp1)) (v : Usize) (hv : r1 = .Ok v) :
    Moves MI rp.staged.val s rp s1 rp1 ∧ NodeK MI config held z fresh s1 rp1 (i.val + 1) := by
  obtain ⟨A, hA, hnd, hfr⟩ := hK
  have hg := hA.good
  obtain ⟨hm1, -, hadd1⟩ := DnsResponderLookupExact.add_answer_ainv MI hlaw hA i hi h1
  obtain ⟨hil', y, hy, I1, -, -⟩ := hadd1 v hv
  obtain ⟨erows, eoct, erl, ezl⟩ := DnsResponderLookupExact.keeps_rows MI hm1.keeps
  refine ⟨hm1, A ++ [y], I1, nd_snoc hnd fun x hx => ?_, fun _ b hb => ?_⟩
  · obtain ⟨j, hj, hjl, hjz, hjx⟩ := hfr hf x hx
    exact nodup_rows MI hg hj hil (by rw [hjz, hcz]) hjx hy
  · rw [erows, eoct]
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, hj, r⟩ := hfr hf b hb; exact ⟨j, by omega, r⟩
    · rw [List.mem_singleton] at hb; subst hb
      exact ⟨i.val, by omega, hil, hcz, hy⟩

theorem nodeK_once (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z : Usize} {fresh : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize}
    (hK : NodeK MI config held z fresh s rp i.val) (hf : ¬ fresh = true) (hi : i.val < s.records_len.val)
    {r1 : core.result.Result Unit responder.resolve.Full} {s1 : responder.Server M Z R B O S X}
    {rp1 : responder.write.Reply}
    (h1 : responder.resolve.Server.add_once MI s rp i = ok (r1, s1, rp1)) (hv : r1 = .Ok ()) :
    Moves MI rp.staged.val s rp s1 rp1 ∧ NodeK MI config held z fresh s1 rp1 (i.val + 1) := by
  obtain ⟨A, hA, hnd, -⟩ := hK
  obtain ⟨-, hm1, -⟩ := DnsResponderLookupExact.add_once_ainv MI hlaw hA i hi h1
  rw [hv] at h1
  obtain ⟨A', I1, hnd'⟩ := add_once_nd MI hlaw hA hnd i hi h1
  exact ⟨hm1, A', I1, hnd', fun h' => absurd h' hf⟩

/-- `node`'s scan (node_loop0) ends with no two copies of one RR in the
answer section. -/
theorem node_loop0_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → NodeK MI config held z fresh s rp i.val → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val ≤ i.val → NodeK MI config held z fresh s rp i.val → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
    intro s rp added i r s' rp' hi hK hz h st hst
    obtain ⟨A, hA, hnd, -⟩ := hK
    obtain ⟨-, ph, I1, -⟩ := DnsResponderLookupExact.node_loop0_end MI hlaw hA z at_ qtype fresh hz added i hi h st hst
    exact ⟨ph, A, I1, hnd⟩
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hK hz h
    exact hend s rp added i r s' rp' (by omega) hK hz h
  | succ n ih =>
    intro s rp added i r s' rp' hn hK hz h st hst
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hK hz h st hst
    have hi : i.val < s.records_len.val := by simpa using hlt
    have hg : StoreGood MI config s := by obtain ⟨A, hA, -⟩ := hK; exact hA.good
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · rename_i hc
      have hcz : ((recordRows MI s)[i.val]'hil).zone = z := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨st0, -, h⟩ := bind_eq_ok h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      split at h
      · split at h
        · rename_i hf
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨hm1, hK1⟩ := nodeK_fresh MI hlaw hK hf hi hil hcz h1 val (branch_cont hcf)
            obtain ⟨-, -, erl, ezl⟩ := DnsResponderLookupExact.keeps_rows MI hm1.keeps
            obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have hi1v := add_one_val hi1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [erl]; omega) (by rw [hi1v]; exact hK1)
              (by rw [ezl]; exact hz) h st hst
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            cases hst
        · rename_i hf
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨hm1, hK1⟩ := nodeK_once MI hlaw hK hf hi h1 (branch_cont hcf)
            obtain ⟨-, -, erl, ezl⟩ := DnsResponderLookupExact.keeps_rows MI hm1.keeps
            obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have hi1v := add_one_val hi1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [erl]; omega) (by rw [hi1v]; exact hK1)
              (by rw [ezl]; exact hz) h st hst
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            cases hst
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have hi1v := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) (nodeK_skip hK (by omega)) hz h st hst
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hi1v := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) (nodeK_skip hK (by omega)) hz h st hst

/-- `node`'s scan (node_loop1) ends with no two copies of one RR in the
answer section. -/
theorem node_loop1_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → NodeK MI config held z fresh s rp i.val → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val ≤ i.val → NodeK MI config held z fresh s rp i.val → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
    intro s rp added i r s' rp' hi hK hz h st hst
    obtain ⟨A, hA, hnd, -⟩ := hK
    obtain ⟨-, ph, I1, -⟩ := DnsResponderLookupExact.node_loop1_end MI hlaw hA z at_ qtype fresh hz added i hi h st hst
    exact ⟨ph, A, I1, hnd⟩
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hK hz h
    exact hend s rp added i r s' rp' (by omega) hK hz h
  | succ n ih =>
    intro s rp added i r s' rp' hn hK hz h st hst
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hK hz h st hst
    have hi : i.val < s.records_len.val := by simpa using hlt
    have hg : StoreGood MI config s := by obtain ⟨A, hA, -⟩ := hK; exact hA.good
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · rename_i hc
      have hcz : ((recordRows MI s)[i.val]'hil).zone = z := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨st0, -, h⟩ := bind_eq_ok h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      split at h
      · split at h
        · rename_i hf
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨hm1, hK1⟩ := nodeK_fresh MI hlaw hK hf hi hil hcz h1 val (branch_cont hcf)
            obtain ⟨-, -, erl, ezl⟩ := DnsResponderLookupExact.keeps_rows MI hm1.keeps
            obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have hi1v := add_one_val hi1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [erl]; omega) (by rw [hi1v]; exact hK1)
              (by rw [ezl]; exact hz) h st hst
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            cases hst
        · rename_i hf
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨hm1, hK1⟩ := nodeK_once MI hlaw hK hf hi h1 (branch_cont hcf)
            obtain ⟨-, -, erl, ezl⟩ := DnsResponderLookupExact.keeps_rows MI hm1.keeps
            obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have hi1v := add_one_val hi1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [erl]; omega) (by rw [hi1v]; exact hK1)
              (by rw [ezl]; exact hz) h st hst
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            cases hst
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have hi1v := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) (nodeK_skip hK (by omega)) hz h st hst
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hi1v := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) (nodeK_skip hK (by omega)) hz h st hst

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
  have hK0 : ∀ fresh : Bool, (fresh = true → rp.answers = 0#usize) →
      NodeK MI config held z fresh s rp (0#usize).val := by
    intro fresh hf
    refine ⟨A, hI, hnd, fun hft b hb => ?_⟩
    have hl : A.length = 0 := by rw [ainv_len hI, hf hft]; rfl
    exact absurd (List.length_pos_of_mem hb) (by omega)
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st0, -, h⟩ := bind_eq_ok h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    split at h
    · exact node_loop0_nd MI hlaw z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl
        (hK0 _ (fun hf => by simpa using hf)) hz h st hst
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        obtain ⟨row, -, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨-, -, -, -, c, hc, y, hyr, -, hck, hym, hI1, -⟩ := hnext val row.data_len rfl
        have hy5 : y.type.val = 5 := by
          rw [DnsResponderLookupChain.type_val hyr, hck, DnsResponderStore.CNAME_val]
        refine ⟨_, _, hI1, nd_snoc hnd fun x hx hsr => ?_⟩
        have hx5 : x.type.val = 5 := by rw [hsr.1.2.2.1]; exact hy5
        exact hnc x hx hx5 (DnsResponderStore.eqv_trans hsr.1.1 hym)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hst
  · exact node_loop1_nd MI hlaw z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl
      (hK0 _ (fun hf => by simpa using hf)) hz h st hst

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
  obtain ⟨t, t2, rfl, -, -⟩ := hk; exact h

theorem wildK_skip {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {z : Usize} {src m : Dns.Name} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {i i1 : Nat} (h : WildK MI config held z src m A0 s rp i) (hi : i ≤ i1) :
    WildK MI config held z src m A0 s rp i1 := by
  obtain ⟨N, hA, hnd, hN⟩ := h
  exact ⟨N, hA, hnd, fun x hx => by obtain ⟨j, hj, r⟩ := hN x hx; exact ⟨j, by omega, r⟩⟩

/-- The end of the wildcard's scan: the answer section as it is. -/
theorem wildcard_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype : U16) (cname : Bool)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
    (added : I32) (i : Usize) {r s' rp'} (hi : s.records_len.val ≤ i.val) (hz : z.val < s.zones_len.val)
    {A : List Dns.RR} (hA : AInv MI config held .Answer A s rp) (hnd : ND A)
    (h : responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp')) :
    ∀ st, r = .Ok st → ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  intro st hst
  rw [responder.resolve.Server.wildcard_loop.eq_def] at h
  simp only [lt_false hi, ↓reduceIte] at h
  split at h
  · split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := negative_ainv MI hlaw hA (by simp [rank]) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨I1, -⟩ := hn1 (branch_cont hcf)
        exact ⟨_, A, I1, hnd⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hst
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := additional_ainv MI hlaw hA h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, A, hn1 (branch_cont hcf), hnd⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hst
  · rename_i pp
    obtain ⟨pa, pl⟩ := pp
    have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
      simpa using h
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨_, A, hA, hnd⟩

/-- `wildcard_loop`: the rows of zone `z` at the wildcard's name `src`,
copied with the name `m` as owner (RFC 4592 3.3.1), each once and in row
order, so no two copies of one RR when none of them is a copy of an RR of
`A0` (`Apart`). -/
theorem wildcard_loop_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype : U16) (cname : Bool)
    (m src : Dns.Name) (A0 : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → z.val < s.zones_len.val → NameIs MI s rp at_ len m →
      (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) star.val src.flat) → src.Valid →
      Apart MI s z m A0 → WildK MI config held z src m A0 s rp i.val →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      ∀ st, r = .Ok st → ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  intro n
  induction n with
  | zero =>
    intro s rp next added i r s' rp' hn hz hat hstar hsv hap hK h
    obtain ⟨N, hA, hnd, -⟩ := hK
    exact wildcard_end MI hlaw z at_ len star qtype cname s rp next added i (by omega) hz hA hnd h
  | succ n ih =>
    intro s rp next added i r s' rp' hn hz hat hstar hsv hap hK h st hst
    by_cases hlt : i < s.records_len
    swap
    · obtain ⟨N, hA, hnd, -⟩ := hK
      exact wildcard_end MI hlaw z at_ len star qtype cname s rp next added i
        (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hz hA hnd h st hst
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨i1, hi1, hi1v⟩ := usize_succ i (DnsResponderStore.records_room hi)
    obtain ⟨N, hA, hnd, hN⟩ := hK
    have hgw := hA.good.toW MI none
    obtain ⟨hil2, y, hrec, hy⟩ := DnsResponderStore.row_view MI hlaw hgw i hi
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨row, hrow, h⟩ := bind_eq_ok h
    rw [hrec, ok.injEq] at hrow; subst hrow
    obtain ⟨bs, -, h⟩ := bind_eq_ok h
    have hK0 : WildK MI config held z src m A0 s rp i1.val :=
      wildK_skip ⟨N, hA, hnd, hN⟩ (by omega)
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      obtain ⟨hzr, -⟩ := hc
      obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
      obtain ⟨stg, hst', h⟩ := bind_eq_ok h
      obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      rw [hoc', ok.injEq] at hoc; subst hoc
      obtain ⟨rest, hrest⟩ := drop_of_at (hstar stg hst')
      obtain ⟨b1, hb1, hb1v⟩ := DnsEngineNames.zones_same_name_rfc oc' stg _ star y.name src _ _
        hy.owner.1 hsv (DnsResponderStore.drop_of_nameAt oc' hov hy.owner) hrest
      obtain ⟨b1', hb1', h⟩ := bind_eq_ok h
      rw [hb1, ok.injEq] at hb1'; subst hb1'
      split at h
      · rename_i hown
        have hyeq : Dns.Name.Equiv y.name src := hb1v.mp hown
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hmm' : ∀ a l, responder.resolve.Owner.Staged at_ len = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
            ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
              Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat := by
          intro a l he
          simp only [responder.resolve.Owner.Staged.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hat
        obtain ⟨hm1, -, -, -, hadd1⟩ := add_inv MI hlaw hA.toInv .Answer le_rfl i _ m hi hmm'
          (addrRow_low _ (by simp [rank])) h1
        obtain ⟨g, dd, L, hb, hf, ho, ha⟩ := hA
        obtain ⟨e1, e2, -, hbadd⟩ := add_built MI hlaw g rp L .Answer i _ m hi hb ho hmm' h1
        have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rename_i val
          obtain ⟨I1, -⟩ := hadd1 val (branch_cont hcf)
          obtain ⟨hil3, y'', hy'', hb1', -, -⟩ := hbadd val (branch_cont hcf)
          rw [hy.rr, Option.some.injEq] at hy''; subst hy''
          obtain ⟨a1, -, h⟩ := bind_eq_ok h
          obtain ⟨nx, -, h⟩ := bind_eq_ok h
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          rw [hi1, ok.injEq] at hi2; subst hi2
          have hk1 := hm1.keeps
          obtain ⟨erows, eoct, erl, ezl⟩ := DnsResponderLookupExact.keeps_rows MI hk1
          have AI1 : AInv MI config held .Answer (A0 ++ (N ++ [{ y with «name» := m }])) s1 rp1 := by
            obtain ⟨g1, d1, L1, hb1, hf1, ho1⟩ := I1
            have e := built_unique hb1 hb1'
            subst e
            refine ⟨g1, d1, _, hb1, hf1, ho1, ?_⟩
            show L.an ++ [{ y with «name» := m }] = A0 ++ (N ++ [{ y with «name» := m }])
            rw [ha, List.append_assoc]
          have hnd1 : ND (A0 ++ (N ++ [{ y with «name» := m }])) := by
            rw [← List.append_assoc]
            refine nd_snoc hnd fun x hx hsr => ?_
            rcases List.mem_append.mp hx with hx | hx
            · exact hap x hx i.val hil2 y hy.rr hzr hsr
            · obtain ⟨j, hj, hjl, y0, hy0, hz0, he0, rfl⟩ := hN x hx
              exact nodup_rows MI g hj hil2 (by rw [hz0, hzr]) hy0 hy.rr
                (sameRR_copy hsr (DnsResponderStore.eqv_trans he0 (DnsResponderStore.eqv_symm hyeq)))
          refine ih s1 rp1 nx a1 i1 r s' rp' (by rw [erl]; omega) (by rw [hzl]; exact hz)
            (hat.moves hm1 hlaw) (fun st' hst'' => ?_) hsv (apart_keeps hk1 hap)
            ⟨N ++ [{ y with «name» := m }], AI1, hnd1, fun x hx => ?_⟩ h st hst
          · obtain ⟨st0, -, -, hst0, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
            obtain ⟨st'', h'', -, htk⟩ := hm1.keeps.stage hst0
            rw [hst'', ok.injEq] at h''; subst h''
            have h1' := hstar st0 hst0
            rw [← htk] at h1'
            exact at_take_mono hm1.staged h1'
          · rw [erows, eoct]
            rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨j, hj, r⟩ := hN x hx; exact ⟨j, by omega, r⟩
            · rw [List.mem_singleton] at hx; subst hx
              exact ⟨i.val, by omega, hil2, y, hy.rr, hzr, hyeq, rfl⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨e, rfl⟩ := from_residual_err hr2
          cases hst
      · obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        rw [hi1, ok.injEq] at hi2; subst hi2
        exact ih s rp next added i1 r s' rp' (by omega) hz hat hstar hsv hap hK0 h st hst
    · obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      rw [hi1, ok.injEq] at hi2; subst hi2
      exact ih s rp next added i1 r s' rp' (by omega) hz hat hstar hsv hap hK0 h st hst

end Wild

section Absent

open DnsResponderLookupNegative DnsResponderLookupAbsent

theorem closest_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (hnd : ND A) (z : Usize) (hz : z.val < s.zones_len.val)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (k : Nat) (hk0 : 0 < k)
    (hkl : k ≤ m.length) (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (rest : Dns.Bytes) (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (ancestor : Usize)
    (hanc : (st.val.drop ancestor.val).map u8b = Dns.Name.flat (m.drop k) ++ rest) (ask : responder.Ask)
    (hap : Apart MI s z m A) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z (at_, len) ancestor ask = ok (r, s', rp')) :
    ∀ stp, r = .Ok stp → (∀ a l, stp ≠ .Missing a l) →
      ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  intro stp hstp hnm
  set src : Dns.Name := Dns.wildcardLabel :: m.drop k with hsrc
  obtain ⟨hsv, hsfl⟩ := valid_star hm.1 hk0 hkl
  -- lengths
  have hstg : rp.staged.val ≤ st.length := by
    obtain ⟨-, -, L, ⟨st0, rows, hst', -, hstg, -⟩, -⟩ := hI
    rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
  have hmat := at_len (hm.2.2 st hst) (flat_pos m)
  have hwl : (wireOf (st.val.take rp.staged.val)).length ≤ rp.staged.val := by
    rw [wireOf_length, List.length_take]; omega
  have hsplit := congrArg List.length (flat_split m k)
  have hl1 := congrArg List.length hrest
  have hl2 := congrArg List.length hanc
  have hdp := flat_pos (m.drop k)
  simp only [List.length_map, List.length_drop, List.length_append] at hsplit hl1 hl2
  have hslen : st.length = st.val.length := rfl
  have hanc_v : ancestor.val + (Dns.Name.flat (m.drop k)).length ≤ rp.staged.val := by omega
  have hmax : st.length ≤ Usize.max := slice_len_le st
  unfold responder.resolve.Server.closest at h
  obtain ⟨st0, hst0, h⟩ := bind_eq_ok h
  rw [hst, ok.injEq] at hst0; subst hst0
  obtain ⟨iend, hiend, h⟩ := bind_eq_ok h
  obtain ⟨e, he, hev⟩ := DnsResponderStore.name_end_loop_flat st (m.drop k) ancestor
    (valid_drop hm.1 k).1 ⟨rest, by have := hanc; rw [List.map_drop] at this; exact this⟩ (by omega)
  unfold zones.name_end at hiend
  rw [he, ok.injEq] at hiend; subst hiend
  obtain ⟨rst, hrst, h⟩ := bind_eq_ok h
  have hrstv := DnsResponderStore.sub_val hrst
  have hrl : rst.val = (Dns.Name.flat (m.drop k)).length := by omega
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  have hxv : x.val = [1#u8, 42#u8] := by
    simp only [lift, ok.injEq] at hx; subst hx; simp [Array.to_slice, Array.make]
  obtain ⟨⟨o1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hm1, -, -⟩ := stage_len_moves MI hlaw s rp x _ _ rp.staged.val le_rfl Ls hLs h1
  have hsh1 := stage_shape MI hlaw s rp x _ _ h1
  obtain ⟨t1, st1, hs1, hst1, hl1', hc1⟩ := stage_prefix MI hlaw s rp x _ _ st hst hstg h1
  rcases hc1 with ⟨rfl, -, -⟩ | ⟨rfl, -, hroom1, i1, hi1v, hrp1, hP1⟩
  · simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hstp
  try simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  subst hs1 hrp1
  have hi1v' : i1.val = rp.staged.val + 2 := by simpa using hi1v
  have hroom1' : rp.staged.val + 2 ≤ st.length := by simpa using hroom1
  have I1 := ainv_staged hI hsh1 hm1 (fun st' h' => by
    rw [hst, ok.injEq] at h'; subst h'; show i1.val ≤ _; rw [hi1v']; exact hroom1')
  have hL1 := hm1.keeps.stageLen hLs hlaw
  obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  rcases o2 with _ | a2
  · simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hstp
  try simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw _ _ _ _ _ le_rfl Ls hL1 h2
  have hsh2 := stage_again_shape MI hlaw _ _ _ _ h2
  obtain ⟨t2, st2, i2, hs2, hst2, hl2', ha2, hrp2, hi2v, hfit2, hi2le, hP2⟩ :=
    stage_again_prefix MI hlaw _ _ ancestor rst st1 hst1 h2
  have I2 := ainv_staged I1 hsh2 hm2 (fun st' h' => by
    rw [hst1, ok.injEq] at h'; subst h'; rw [hrp2]; exact hi2le)
  have hm12 := hm1.trans (moves_mono hm2 hm1.staged)
  have hm2n := (hm.moves hm1 hlaw).moves hm2 hlaw
  subst hs2 hrp2
  -- the wildcard name staged at `rp.staged`
  have hP1' : st1.val.take i1.val = st.val.take rp.staged.val ++ [1#u8, 42#u8] := by
    rw [hP1, hxv]; simp
  have hseg : (st1.val.drop ancestor.val).take rst.val = (st.val.drop ancestor.val).take rst.val := by
    apply take_drop_of_take (p := rp.staged.val)
    · have e1 := congrArg (List.take rp.staged.val) hP1'
      rw [List.take_take, Nat.min_eq_left (by omega)] at e1
      rw [e1, List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
    · omega
  have hsegw : wireOf ((st.val.drop ancestor.val).take rst.val) = Dns.Name.flat (m.drop k) := by
    have : wireOf ((st.val.drop ancestor.val).take rst.val) =
        ((st.val.drop ancestor.val).map u8b).take rst.val := by
      simp only [wireOf, List.map_take]; rfl
    rw [this, hanc, hrl, List.take_left]
  have hP2' : st2.val.take i2.val = st.val.take rp.staged.val ++ [1#u8, 42#u8] ++
      (st.val.drop ancestor.val).take rst.val := by
    rw [hP2, hP1', hseg]
  have hstar : Dns.Wire.At (wireOf (st2.val.take i2.val)) rp.staged.val src.flat := by
    refine ⟨[], ?_⟩
    have hlen : (wireOf (st.val.take rp.staged.val)).length = rp.staged.val := by
      rw [wireOf_length, List.length_take]; omega
    rw [hP2', wireOf_append, wireOf_append, List.append_assoc, List.drop_left' hlen, hsegw, hsrc,
      name_flat_cons', List.append_nil]
    rfl
  obtain ⟨st2', hst2', h⟩ := bind_eq_ok h
  rw [hst2, ok.injEq] at hst2'; subst hst2'
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨L, hbL, -, -, haL⟩ := I2.rows
    unfold responder.resolve.Server.wildcard at h
    obtain ⟨bb, -, h⟩ := bind_eq_ok h
    exact wildcard_loop_nd MI hlaw z at_ len rp.staged rp.qtype _ m src A _
      { s with arenas := { s.arenas with stage := t2 } } _ none 0#i32 0#usize
      r s' rp' le_rfl hz hm2n (fun st' h' => by rw [hst2, ok.injEq] at h'; subst h'; exact hstar) hsv
      (apart_keeps hm12.keeps hap) ⟨[], by simpa using I2, by simpa using hnd, fun x hx => by cases hx⟩ h stp hstp
  · have I3 : AInv MI config held .Answer A { s with arenas := { s.arenas with stage := t2 } } rp :=
      ainv_staged hI ⟨t2, rfl, Or.inl ⟨rfl, rfl⟩⟩ ⟨hm12.keeps, le_rfl, rfl, rfl, rfl, rfl, rfl, hm12.keeps.room (le_refl _)⟩
        (fun st' h' => by rw [hst, ok.injEq] at h'; subst h'; exact hstg)
    have hnx := nxdomain_spec MI hlaw I3 z at_ len hz ask h
    cases stp with
    | Done => exact ⟨_, A, (hnx.1 hstp).1, hnd⟩
    | Next a l => exact absurd hstp (hnx.2 a l)
    | Missing a l => exact absurd rfl (hnm a l)

/-- `absent`'s loop over the ancestors of the name: the wildcard below the
first one the zone holds (`closest_nd`), or NXDOMAIN. -/
theorem absent_loop_nd (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (st : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) (m : Dns.Name) (rest : Dns.Bytes)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (hlab : labels.val = m.length) (hnd : ND A)
    (hap : Apart MI s z m A) :
    ∀ n (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ n → 1 ≤ j.val →
      AInv MI config held .Answer A s rp → NameIs MI s rp at_ len m →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask st labels j = ok (r, s', rp') →
      ∀ stp, r = .Ok stp → (∀ a l, stp ≠ .Missing a l) →
        ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
  have hnx : ∀ (rp : responder.write.Reply) r s' rp', AInv MI config held .Answer A s rp →
      responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp') →
      ∀ stp, r = .Ok stp → (∀ a l, stp ≠ .Missing a l) →
        ∃ ph A', AInv MI config held ph A' s' rp' ∧ ND A' := by
    intro rp r s' rp' hI h stp hstp hnm
    have hn := nxdomain_spec MI hlaw hI z at_ len hz ask h
    subst hstp
    cases stp with
    | Done => exact ⟨_, A, (hn.1 rfl).1, hnd⟩
    | Next a l => exact absurd rfl (hn.2 a l)
    | Missing a l => exact absurd rfl (hnm a l)
  intro n
  induction n with
  | zero =>
    intro rp j r s' rp' hn hj1 hI hm h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    exact hnx rp r s' rp' hI h
  | succ n ih =>
    intro rp j r s' rp' hn hj1 hI hm h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · rename_i hjl
      have hjv : j.val ≤ labels.val := by scalar_tac
      obtain ⟨anc, hanc, h⟩ := bind_eq_ok h
      obtain ⟨pos, hpos, hposd⟩ := skip_spec st at_ j m rest (by omega) hm.1.1 hrest
      rw [hpos, ok.injEq] at hanc; subst hanc
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      split at h
      · exact closest_nd MI hlaw hI hnd z hz at_ len m hm j.val (by omega) (by omega) st hst rest hrest pos
          hposd ask hap h
      · obtain ⟨j1, hj1', h⟩ := bind_eq_ok h
        have := add_one_val hj1'
        exact ih rp j1 r s' rp' (by omega) (by omega) hI hm h
    · exact hnx rp r s' rp' hI h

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
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨labels, hlab, h⟩ := bind_eq_ok h
  obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 st hst)
  obtain ⟨lv, hlv, hlvv⟩ := DnsEngineNames.zones_labels_rfc st at_ m rest hm.1 hrest
  rw [hlv, ok.injEq] at hlab; subst hlab
  exact absent_loop_nd MI hlaw s z at_ len ask st lv hz m rest hst hrest hlvv hnd hap _ rp 1#usize r s' rp' le_rfl
    (by simp) hI hm h

end Absent

/-! ## The walk -/

section Walk

open DnsResponderLift DnsResponderLookupDone DnsResponderLookupNegative DnsResponderLookupContent
open DnsResponderLookupMisc (TInv NoC old_at clash one_name_ttl)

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
  obtain ⟨hAI, hzs, hrc, ⟨m, hmv, hml, hmat⟩, hfst, hone, hkind⟩ := hT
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
    obtain ⟨hs1, st', bl, hst', -, hrp⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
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
    exact ⟨_, A, (referral_ainv MI hlaw hAI (by simp [rank]) _ _ href).2.2.2 rfl, hnd⟩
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
    obtain ⟨hj0, y0, hdl, hrr0, hzz, hkk, hmy0, -⟩ := dname_above_some MI hlaw hg z st at_ m rest hmv hrest d hdab
    obtain ⟨hil, y, t, hyr, hyt, htv, hy39, hdone, hnext⟩ :=
      DnsResponderLookupExact.dname_ainv MI hlaw (hAh (first || rp.aa)) d at_ len hdl (fun hj => hkk) m hmv hml
        hmat hdn
    have hrcx : ({ rp with aa := first || rp.aa } : responder.write.Reply).rcode ≠ responder.write.YXDOMAIN := by
      show rp.rcode ≠ _; rw [hrc]; exact noerror_ne_yx
    have hc5 : (DnsResponderLookupExact.synthCname m y t).type.val = 5 := by
      unfold DnsResponderLookupExact.synthCname; rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]
    have hsyn : ∀ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) → ND A1 →
        ND (A1 ++ [DnsResponderLookupExact.synthCname m y t]) := by
      intro A1 hA1 h1
      refine nd_snoc h1 fun a ha hsr => ?_
      have ha5 : a.type.val = 5 := by rw [hsr.1.2.2.1]; exact hc5
      rcases hA1 with ⟨rfl, -⟩ | rfl
      · exact hnc a ha ha5 hsr.1.1
      · rcases List.mem_append.mp ha with ha | ha
        · exact hnc a ha ha5 hsr.1.1
        · rw [List.mem_singleton] at ha; subst ha; rw [hy39] at ha5; cases ha5
    cases stp with
    | Done =>
      obtain ⟨A1, hA1, hout⟩ := hdone rfl
      rcases hout with ⟨hI1, hyx, -⟩ | ⟨-, hsh, -, -, hI1⟩
      · exact ⟨_, A1, hI1, dname_A1 MI hlaw (hAh (first || rp.aa)) hnd hrcx d at_ len hdl hdn hyr hA1
          (x := DnsResponderLookupExact.synthCname m y t) (Or.inl ⟨hI1, hyx⟩)⟩
      · exact ⟨_, _, hI1, hsyn A1 hA1 (dname_A1 MI hlaw (hAh (first || rp.aa)) hnd hrcx d at_ len hdl hdn hyr hA1
          (Or.inr ⟨hI1, hsh.1⟩))⟩
    | Next a l =>
      obtain ⟨A1, hA1, hsh, -, -, -, -, hI1, -⟩ := hnext a l rfl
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
    have hZm := DnsResponderStore.zoneOf_mem MI s z.val hzl
    have hf := zone_rr_facts MI hg z.val hzl
    have hap : Apart MI s z m A := by
      intro a ha j hj y hy hyz hsr
      have hab := hsr.1
      have hyM : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 :=
        (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hyz], hy⟩
      obtain ⟨-, -, zd, hzd, hzdc, hzdn, haz⟩ := old_at hnc ha (hkind a ha) hab.1
      exact clash MI hg (by rw [hzs]; exact hzd) hZm (hzdc.trans (hab.2.1.trans (hf y hyM).1)) hzdn
        (contains_congr (DnsResponderStore.eqv_symm hab.1) hcont)
        ⟨a, haz, hzdc.symm, hzdn.1, DnsResponderStore.below_refl _⟩
        (fun hx => hnex ⟨hx.choose, hx.choose_spec.1, hx.choose_spec.2.1, hx.choose_spec.2.2.1,
          DnsResponderStore.below_congr (DnsResponderStore.eqv_refl _) hab.1 hx.choose_spec.2.2.2⟩)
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
    obtain ⟨-, -, L', hb', -, -, ha'⟩ := hI'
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
  intro config s query ask m q Q asked t len1 s1 self1 rp1 L hc
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨hg, hd, hqr, hop, hq1, hver0, hxfr, hcls, hread, hid, hfl, hkind, hclass, hn, hs, ht, hlen1, hl1, hat1,
    hfol, hb, hf⟩ := hc
  exact follows_nd MI hlaw hF ⟨I0, rfl, hrc0, ⟨_, hn0⟩, fun _ => rfl, (fun a ha => by cases ha),
    fun a ha => by cases ha⟩ List.Pairwise.nil L hb

end DnsResponderLookupAnswerNoDup

#print axioms DnsResponderLookupAnswerNoDup.add_once_nd
#print axioms DnsResponderLookupAnswerNoDup.dname_A1
#print axioms DnsResponderLookupAnswerNoDup.node_nd
#print axioms DnsResponderLookupAnswerNoDup.absent_nd
#print axioms DnsResponderLookupAnswerNoDup.follows_nd
#print axioms DnsResponderLookupAnswerNoDup.done_answerNoDup

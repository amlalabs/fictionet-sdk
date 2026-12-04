import DnsEngine.Lemmas.Responder.Lookup.Negative.Base

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt

namespace DnsResponderLookupNegative
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-! ## The walk of `Server::follow`

`Follows` lists the `one_name` calls of a completed answer; `OneName` says
which branch of `one_name` a call took, with the results of the store's
tests on the name. Each zone rule is proved by induction on `Follows` from
what the branch's function does. -/

/-- `Server::follow` from the name at `at_` (`first` for the question's)
completes the answer in server `s'` and reply `rp'`: one `one_name` call per
name followed, each but the last going on to the next name (`Step::Next`),
the last completing the answer (`Step::Done`). -/
inductive Follows (MI : responder.Memory M Z R B O S X) (ask : responder.Ask) :
    responder.Server M Z R B O S X → responder.write.Reply → Usize → Usize → Bool →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | done {s rp at_ len first s' rp'} :
      responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp') →
      Follows MI ask s rp at_ len first s' rp'
  | next {s rp at_ len first s1 rp1 a l s' rp'} :
      responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1) →
      Follows MI ask s1 rp1 a l false s' rp' → Follows MI ask s rp at_ len first s' rp'

theorem follow_loop_follows (MI : responder.Memory M Z R B O S X) (ask : responder.Ask) (turns : Usize) :
    ∀ m (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) (first : Bool)
      (turn : Usize) s' rp', turns.val - turn.val ≤ m →
      responder.resolve.Server.follow_loop MI s rp ask at_ len first turns turn = ok (.Ok .Done, s', rp') →
      Follows MI ask s rp at_ len first s' rp' := by
  intro m
  induction m with
  | zero =>
    intro s rp at_ len first turn s' rp' hn h
    rw [responder.resolve.Server.follow_loop] at h
    simp only [lt_false (by omega : turns.val ≤ turn.val), ↓reduceIte] at h
    simp at h
  | succ m ih =>
    intro s rp at_ len first turn s' rp' hn h
    rw [responder.resolve.Server.follow_loop] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        rw [hr1] at h1
        split at h
        · rename_i nx nl
          obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
          have := add_one_val ht1
          exact Follows.next h1 (ih s1 rp1 nx nl false t1 s' rp' (by omega) h)
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, rfl⟩ := h
          exact Follows.done h1
        · simp at h
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        simp at h
    · simp at h

/-- A completed answer is a `Follows` from the question's name. -/
theorem follow_follows (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (ask : responder.Ask) {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.follow MI s rp ask = ok (.Ok .Done, s', rp')) :
    Follows MI ask s rp 0#usize rp.qname_len true s' rp' := by
  unfold responder.resolve.Server.follow at h
  obtain ⟨sec, -, h⟩ := bind_eq_ok h
  obtain ⟨turns, -, h⟩ := bind_eq_ok h
  exact follow_loop_follows MI ask turns _ s rp 0#usize rp.qname_len true 0#usize s' rp' le_rfl h

/-- The branch one `one_name` call takes, for the name at `at_` of the
stage `st`: a name followed before (a CNAME loop, RFC 1034 3.6.2), a name in
no zone held (`outside` for the question's name), or the zone `z` that
answers it (`ds_zone` of the closest, `best_zone`), and there a referral, a
DS query at the cut, the name's data (`node`), an empty non-terminal
(NODATA), a DNAME above it, or neither (`absent`: wildcard or NXDOMAIN). `aa`
is the AA flag the branch sets: on for the question's name in a zone. -/
inductive OneName (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (at_ len : Usize) (first : Bool) (ask : responder.Ask) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | loop : first = false → responder.resolve.Server.followed MI s rp at_ = ok true →
      OneName MI s rp at_ len first ask (.Ok .Done) s { rp with rcode := responder.write.SERVFAIL }
  | outsideFirst {st s1 rp1} : first = true →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok none →
      responder.resolve.Server.outside MI s rp at_ = ok (s1, rp1) →
      OneName MI s rp at_ len first ask (.Ok .Done) s1 rp1
  | outsideLater {st} : first = false → responder.resolve.Server.followed MI s rp at_ = ok false →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok none →
      OneName MI s rp at_ len first ask (.Ok .Done) s rp
  | referral {st best z cut b s1 rp1} : (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok (some cut) →
      responder.resolve.Server.at_cut MI s cut at_ = ok b →
      ¬ (rp.qtype = responder.store.DS ∧ b = true) →
      responder.resolve.Server.referral MI s rp z cut = ok (.Ok (), s1, rp1) →
      OneName MI s rp at_ len first ask (.Ok .Done) s1 rp1
  | dsNode {st best z cut r s' rp'} : (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok (some cut) →
      responder.resolve.Server.at_cut MI s cut at_ = ok true → rp.qtype = responder.store.DS →
      responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (r, s', rp') →
      OneName MI s rp at_ len first ask r s' rp'
  | node {st best z r s' rp'} : (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok none →
      responder.store.Server.exists_at MI s z st at_ = ok true →
      responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (r, s', rp') →
      OneName MI s rp at_ len first ask r s' rp'
  | ent {st best z s1 rp1} : (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok none →
      responder.store.Server.exists_at MI s z st at_ = ok false →
      responder.store.Server.name_exists MI s z st at_ = ok true →
      responder.resolve.Server.negative MI s { rp with aa := first || rp.aa } z responder.write.NOERROR =
        ok (.Ok (), s1, rp1) →
      OneName MI s rp at_ len first ask (.Ok .Done) s1 rp1
  | dname {st best z d r s' rp'} : (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok none →
      responder.store.Server.exists_at MI s z st at_ = ok false →
      responder.store.Server.name_exists MI s z st at_ = ok false →
      responder.store.Server.dname_above MI s z st at_ = ok (some d) →
      responder.resolve.Server.dname MI s { rp with aa := first || rp.aa } d at_ len = ok (r, s', rp') →
      OneName MI s rp at_ len first ask r s' rp'
  | absent {st best z r s' rp'} : (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some best) →
      responder.resolve.Server.ds_zone MI s best rp.qtype at_ = ok z →
      responder.store.Server.cut_of MI s z st at_ = ok none →
      responder.store.Server.exists_at MI s z st at_ = ok false →
      responder.store.Server.name_exists MI s z st at_ = ok false →
      responder.store.Server.dname_above MI s z st at_ = ok none →
      responder.resolve.Server.absent MI s { rp with aa := first || rp.aa } z at_ len ask = ok (r, s', rp') →
      OneName MI s rp at_ len first ask r s' rp'

theorem aa_ite (first aa : Bool) {b : Bool} (h : (if first = true then ok true else ok aa : Result Bool) = ok b) :
    b = (first || aa) := by
  cases first <;> simp at h <;> simp [h]

/-- Every `one_name` call that does not run out of room is one of the
branches of `OneName`. -/
theorem one_name_cases (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (at_ len : Usize) (first : Bool) (ask : responder.Ask)
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) (v : responder.resolve.Step)
    (hv : r = .Ok v) : OneName MI s rp at_ len first ask (.Ok v) s' rp' := by
  subst hv
  unfold responder.resolve.Server.one_name at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  split at h
  · rename_i hc
    have hf : first = false := by cases first <;> simp_all
    have hbt : b = true := by cases b <;> simp_all
    subst hbt
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    simp only [core.result.Result.Ok.injEq] at h1
    subst h1
    exact OneName.loop hf hb
  rename_i hc
  have hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false := by
    cases first <;> cases b <;> simp_all
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨zone, hzone, h⟩ := bind_eq_ok h
  split at h
  · split at h
    · rename_i hf
      obtain ⟨⟨s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h2, rfl, rfl⟩ := h
      simp only [core.result.Result.Ok.injEq] at h2
      subst h2
      exact OneName.outsideFirst hf hst hzone h1
    · rename_i hf
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨h2, rfl, rfl⟩ := h
      simp only [core.result.Result.Ok.injEq] at h2
      subst h2
      have hf' : first = false := by simpa using hf
      have hb' : responder.resolve.Server.followed MI s rp at_ = ok false := by
        rcases hnl with h | h
        · exact absurd h hf
        · exact h
      exact OneName.outsideLater hf' hb' hst hzone
  · rename_i best
    obtain ⟨z, hz, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      have e1 := aa_ite first rp.aa hb1
      subst e1
      obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      split at h
      · rename_i hb2t
        subst hb2t
        exact OneName.node hnl hst hzone hz ho hb2 h
      · rename_i hb2f
        have hb2' : b2 = false := by simpa using hb2f
        subst hb2'
        obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
        split at h
        · rename_i hb3t
          subst hb3t
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · have hr1 := branch_cont hcf
            rw [hr1] at h1
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨h2, rfl, rfl⟩ := h
            simp only [core.result.Result.Ok.injEq] at h2
            subst h2
            exact OneName.ent hnl hst hzone hz ho hb2 hb3 h1
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            simp at h
        · rename_i hb3f
          have hb3' : b3 = false := by simpa using hb3f
          subst hb3'
          obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
          split at h
          · exact OneName.absent hnl hst hzone hz ho hb2 hb3 ho1 h
          · exact OneName.dname hnl hst hzone hz ho hb2 hb3 ho1 h
    · rename_i cut
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hq, rfl⟩ := hc
        obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
        have e2 := aa_ite first rp.aa hb2
        subst e2
        exact OneName.dsNode hnl hst hzone hz ho hb1 hq h
      · rename_i hc
        have hc' : ¬ (rp.qtype = responder.store.DS ∧ b1 = true) := by
          simpa [Bool.and_eq_true, decide_eq_true_eq] using hc
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · have hr1 := branch_cont hcf
          rw [hr1] at h1
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨h2, rfl, rfl⟩ := h
          simp only [core.result.Result.Ok.injEq] at h2
          subst h2
          exact OneName.referral hnl hst hzone hz ho hb1 hc' h1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          obtain ⟨e, rfl⟩ := from_residual_err hr2
          simp at h

/-! ## The wildcard's rows -/

/-- The stage holds the valid name `n` at `a`, of `l` octets, inside the
staged octets. -/
def NameIs (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (a l : Usize) (n : Dns.Name) : Prop :=
  n.Valid ∧ l.val = n.flat.length ∧
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val n.flat

theorem NameIs.moves {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {a l : Usize} {n : Dns.Name} (h : NameIs MI s rp a l n)
    (hm : Moves MI rp.staged.val s rp s' rp') (hlaw : DnsResponderArena.MemoryLawful MI) :
    NameIs MI s' rp' a l n := by
  obtain ⟨hv, hl, hat⟩ := h
  refine ⟨hv, hl, fun st' h' => ?_⟩
  obtain ⟨st, _, _, _hr28⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst, -⟩ := _hr28
  obtain ⟨st'', h'', -, htk⟩ := hm.keeps.stage hst
  rw [h', ok.injEq] at h''; subst h''
  have h1 := hat st hst
  rw [← htk] at h1
  exact at_take_mono hm.staged h1

theorem NameIs.nameIn {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {a l : Usize} {n : Dns.Name} (h : NameIs MI s rp a l n) :
    NameIn MI s rp a l := ⟨n, h.1, h.2.1, h.2.2⟩

theorem NameIs.head {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {a l : Usize} {n : Dns.Name} (h : NameIs MI s rp a l n) (c : U16)
    (aa b : Bool) : NameIs MI s { rp with rcode := c, aa := aa, blocked := b } a l n := h

/-- Record row `j` of zone `z` stands for `y`, owned by the wildcard's name
`src`, of a TYPE the QTYPE selects or CNAME: a row `wildcard` answers
from (RFC 4592 3.3.1, RFC 1034 4.3.3). -/
def AtSrc (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (qtype : U16) (cname : Bool) (src : Dns.Name) (j : Nat) (y : Dns.RR) : Prop :=
  ∃ hj : j < (recordRows MI s).length, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
    ((recordRows MI s)[j]'hj).zone = z ∧ Dns.Name.Equiv y.name src ∧
    (Dns.QuestionSelectsType qtype.val y.type.val ∨ (y.type.val = Dns.RRType.cname ∧ cname = true))

theorem AtSrc.keeps {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (hk : Keeps MI k s s') {z : Usize} {qtype : U16} {cname : Bool} {src : Dns.Name} {j : Nat} {y : Dns.RR}
    (h : AtSrc MI s z qtype cname src j y) : AtSrc MI s' z qtype cname src j y := by
  obtain ⟨t, t2, rfl, _hr27⟩ := hk; obtain ⟨-, -⟩ := _hr27; exact h

theorem AtSrc.keeps' {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (hk : Keeps MI k s s') {z : Usize} {qtype : U16} {cname : Bool} {src : Dns.Name} {j : Nat} {y : Dns.RR}
    (h : AtSrc MI s' z qtype cname src j y) : AtSrc MI s z qtype cname src j y := by
  obtain ⟨t, t2, rfl, _hr26⟩ := hk; obtain ⟨-, -⟩ := _hr26; exact h

theorem atSrc_eq {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {z : Usize}
    {qtype : U16} {cname : Bool} {src : Dns.Name} {j : Nat} {y y' : Dns.RR} (h : AtSrc MI s z qtype cname src j y)
    (hj : j < (recordRows MI s).length) (hy : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y') :
    y = y' := by
  obtain ⟨hj', hr, -⟩ := h
  rw [hy] at hr
  exact (Option.some.inj hr).symm

theorem iadd_val {ty} {x y z : IScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := IScalar.add_equiv x y; simp only [h] at this; exact this.2.1

theorem ANY_val : responder.resolve.ANY.val = 255 := by unfold responder.resolve.ANY; rfl

/-- The answer section is `A0` and then RRs of rows `wildcard` answers from,
with the name `m` as owner. -/
def WildAn (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (qtype : U16) (cname : Bool) (src m : Dns.Name) (A0 an : List Dns.RR) : Prop :=
  ∃ N, an = A0 ++ N ∧ ∀ x ∈ N, ∃ j y, AtSrc MI s z qtype cname src j y ∧ x = { y with «name» := m }

theorem WildAn.keeps {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (hk : Keeps MI k s s') {z : Usize} {qtype : U16} {cname : Bool} {src m : Dns.Name} {A0 an : List Dns.RR}
    (h : WildAn MI s z qtype cname src m A0 an) : WildAn MI s' z qtype cname src m A0 an := by
  obtain ⟨t, t2, rfl, _hr25⟩ := hk; obtain ⟨-, -⟩ := _hr25; exact h

theorem sameRR_refl' (a : Dns.RR) : Dns.SameRR a a := ⟨⟨rfl, rfl, rfl, ⟨rfl, fun _ => rfl⟩⟩, rfl⟩

/-- `wildcard_loop`: every row of zone `z` at the wildcard's name `src`
whose TYPE the QTYPE selects, and its CNAME, with the name `m` as owner
(RFC 4592 3.3.1: "set the owner of the RR to be QNAME"); then the CNAME's
target when the QTYPE is neither CNAME nor `*`, NODATA with the SOA when
there is no such row, the additional addresses otherwise. -/
theorem wildcard_loop_spec (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype : U16) (cname : Bool)
    (m src : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp' (L : Secs),
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → Built MI s rp L →
      z.val < s.zones_len.val → rp.rcode = responder.write.NOERROR → rp.aa = aa0 →
      NameIs MI s rp at_ len m → (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) star.val src.flat) → src.Valid →
      WildAn MI s z qtype cname src m A0 L.an →
      (∀ j, j < i.val → ∀ y, AtSrc MI s z qtype cname src j y → ∃ x ∈ L.an, Dns.SameRR x { y with «name» := m }) →
      (added = 0#i32 → ∀ j, j < i.val → ∀ y, ¬ AtSrc MI s z qtype cname src j y) → 0 ≤ added.val →
      (∀ a l, next = some (a, l) → qtype.val ≠ 5 ∧ qtype.val ≠ 255 ∧
        ∃ j y t, AtSrc MI s z qtype cname src j y ∧ y.type.val = 5 ∧ y.rdata = .cname t ∧ NameIs MI s rp a l t) →
      (next = none → qtype.val ≠ 5 → qtype.val ≠ 255 → ∀ j, j < i.val → ∀ y, AtSrc MI s z qtype cname src j y →
        y.type.val ≠ 5) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      (r = .Ok .Done → ∃ L', Built MI s' rp' L' ∧ Inv MI config held .Extra s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0 ∧ WildAn MI s' z qtype cname src m A0 L'.an ∧
        (∀ j y, AtSrc MI s' z qtype cname src j y → ∃ x ∈ L'.an, Dns.SameRR x { y with «name» := m }) ∧
        (qtype.val ≠ 5 → qtype.val ≠ 255 → ∀ j y, AtSrc MI s' z qtype cname src j y → y.type.val ≠ 5)) ∧
      (∀ a l, r = .Ok (.Next a l) → ∃ t L', NameIs MI s' rp' a l t ∧ Inv MI config held .Answer s' rp' ∧
        Built MI s' rp' L' ∧ rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0 ∧
        WildAn MI s' z qtype cname src m A0 L'.an ∧
        (∀ j y, AtSrc MI s' z qtype cname src j y → ∃ x ∈ L'.an, Dns.SameRR x { y with «name» := m }) ∧
        qtype.val ≠ 5 ∧ qtype.val ≠ 255 ∧
        ∃ j y, AtSrc MI s' z qtype cname src j y ∧ y.type.val = 5 ∧ y.rdata = .cname t) := by
  intro n
  induction n with
  | zero =>
    intro s rp next added i r s' rp' L hn hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone h
    have hend : ∀ j y, AtSrc MI s z qtype cname src j y → j < i.val := by
      rintro j y ⟨hj, -⟩
      rw [DnsResponderStore.recordRows_length MI (hI.good.toW MI none)] at hj; omega
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · split at h
      · rename_i had
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hA : AInv MI config held .Answer L.an s rp := by
          have _hs24 := hI; have g := _hs24.good; have d := _hs24.data
          obtain ⟨L', hb', hf, ho⟩ := _hs24.rows
          rw [built_unique hb hb'] at *
          exact {
            good := g,
            data := d,
            rows := ⟨L', hb', hf, ⟨ho, rfl⟩⟩ }
        obtain ⟨hm1, hn1⟩ := negative_ainv MI hlaw hA (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨I1, e1, e2, -⟩ := hn1 (branch_cont hcf)
          refine ⟨fun _ => ?_, fun a l hal => (by cases hal)⟩
          have _hs22 := I1; have g1 := _hs22.good; have d1 := _hs22.data
          obtain ⟨L1, hb1, hf1, _hr23⟩ := _hs22.rows; obtain ⟨ho1, ha1⟩ := _hr23
          refine ⟨L1, hb1, AInv.toInv (AInv.mono {
            good := g1,
            data := d1,
            rows := ⟨L1, hb1, hf1, ⟨ho1, ha1⟩⟩ } (by simp [rank])), ⟨e1, by rw [e2, haa], by rw [ha1]; exact hwa.keeps hm1.keeps, ⟨fun j y hy => ?_, fun _ _ j y hy => ?_⟩⟩⟩
          · exact absurd (hy.keeps' hm1.keeps) (hadd had j (hend j y (hy.keeps' hm1.keeps)) y)
          · exact absurd (hy.keeps' hm1.keeps) (hadd had j (hend j y (hy.keeps' hm1.keeps)) y)
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          obtain ⟨e, rfl⟩ := from_residual_err hr2
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hA : AInv MI config held .Answer L.an s rp := by
          have _hs21 := hI; have g := _hs21.good; have d := _hs21.data
          obtain ⟨L', hb', hf, ho⟩ := _hs21.rows
          rw [built_unique hb hb'] at *
          exact {
            good := g,
            data := d,
            rows := ⟨L', hb', hf, ⟨ho, rfl⟩⟩ }
        obtain ⟨hs1, hn1⟩ := additional_ainv MI hlaw hA h1
        obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
        have hm1 := additional_moves MI hlaw rp.staged.val Ls s rp le_rfl hLs h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨fun _ => ?_, fun a l hal => (by cases hal)⟩
          have _hs19 := hn1 (branch_cont hcf); have g1 := _hs19.good; have d1 := _hs19.data
          obtain ⟨L1, hb1, hf1, _hr20⟩ := _hs19.rows; obtain ⟨ho1, ha1⟩ := _hr20
          obtain ⟨e1, e2, -⟩ := hs1
          refine ⟨L1, hb1, {
            good := g1,
            data := d1,
            rows := ⟨L1, hb1, hf1, ho1⟩ }, ⟨by rw [e1, hrc], by rw [e2, haa], by rw [ha1]; exact hwa.keeps hm1.keeps, ⟨fun j y hy => ?_, fun h5 h255 j y hy => ?_⟩⟩⟩
          · rw [ha1]; exact hdone j (hend j y (hy.keeps' hm1.keeps)) y (hy.keeps' hm1.keeps)
          · exact hnone rfl h5 h255 j (hend j y (hy.keeps' hm1.keeps)) y (hy.keeps' hm1.keeps)
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          obtain ⟨e, rfl⟩ := from_residual_err hr2
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
    · rename_i pp
      obtain ⟨pa, pl⟩ := pp
      have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
        simpa using h
      obtain ⟨rfl, rfl, rfl⟩ := h'
      refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
      simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      obtain ⟨h5, h255, j, _hr17⟩ := hnext _ _ rfl; obtain ⟨y, t, hy, _hr18⟩ := _hr17
      obtain ⟨hy5, hyt, hn⟩ := _hr18
      exact ⟨t, L, hn, ⟨hI, hb, hrc, ⟨haa, hwa, fun j' y' hy' => hdone j' (hend j' y' hy') y' hy', ⟨h5, h255, j, ⟨y, hy, hy5, hyt⟩⟩⟩⟩⟩
  | succ n ih =>
    intro s rp next added i r s' rp' L hn hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨i1, hi1, hi1v⟩ := usize_succ i (DnsResponderStore.records_room hi)
      have hgw := hI.good.toW MI none
      obtain ⟨hil2, y, hrec, hy⟩ := DnsResponderStore.row_view MI hlaw hgw i hi
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      rw [hrec, ok.injEq] at hrow; subst hrow
      obtain ⟨bs, hbs, h⟩ := bind_eq_ok h
      obtain ⟨bs', hbs', hbsv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil2).kind
      rw [hbs', ok.injEq] at hbs; subst hbs
      obtain ⟨hty, hcl, -⟩ := DnsResponderStore.rrOf_fields hy.rr
      have htyv : y.type.val = ((recordRows MI s)[i.val]'hil2).kind.val := by rw [hty]; rfl
      -- a row not taken: the invariant moves to the next row
      have skip : ¬ AtSrc MI s z qtype cname src i.val y →
          (∀ j, j < i1.val → ∀ y', AtSrc MI s z qtype cname src j y' → ∃ x ∈ L.an, Dns.SameRR x { y' with «name» := m }) ∧
          (added = 0#i32 → ∀ j, j < i1.val → ∀ y', ¬ AtSrc MI s z qtype cname src j y') ∧
          (next = none → qtype.val ≠ 5 → qtype.val ≠ 255 → ∀ j, j < i1.val → ∀ y', AtSrc MI s z qtype cname src j y' →
            y'.type.val ≠ 5) := by
        intro hna
        have hsame : ∀ j, j < i1.val → ∀ y', AtSrc MI s z qtype cname src j y' → j < i.val := by
          intro j hj y' hy'
          rcases Nat.lt_or_ge j i.val with h' | h'
          · exact h'
          · exfalso
            have hji : j = i.val := by omega
            subst hji
            have e := atSrc_eq hy' hil2 hy.rr
            subst e
            exact hna hy'
        exact ⟨fun j hj y' hy' => hdone j (hsame j hj y' hy') y' hy',
          fun h0 j hj y' hy' => hadd h0 j (hsame j hj y' hy') y' hy',
          fun h1 h2 h3 j hj y' hy' => hnone h1 h2 h3 j (hsame j hj y' hy') y' hy'⟩
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
        obtain ⟨hzr, hsel⟩ := hc
        obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
        obtain ⟨st, hst, h⟩ := bind_eq_ok h
        obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
        rw [hoc', ok.injEq] at hoc; subst hoc
        obtain ⟨rest, hrest⟩ := drop_of_at (hstar st hst)
        obtain ⟨b1, hb1, hb1v⟩ := DnsEngineNames.zones_same_name_rfc oc' st _ star y.name src _ _
          hy.owner.1 hsv (DnsResponderStore.drop_of_nameAt oc' hov hy.owner) hrest
        obtain ⟨b1', hb1', h⟩ := bind_eq_ok h
        rw [hb1, ok.injEq] at hb1'; subst hb1'
        have hsel' : Dns.QuestionSelectsType qtype.val y.type.val ∨
            (y.type.val = Dns.RRType.cname ∧ cname = true) := by
          rcases hsel with hs | ⟨hs, hcn⟩
          · left; rw [htyv]; exact hbsv.mp hs
          · right; exact ⟨by rw [htyv, hs]; exact DnsResponderStore.CNAME_val, hcn⟩
        split at h
        · -- the row is the wildcard's: added with the name as owner
          rename_i hown
          have hyeq : Dns.Name.Equiv y.name src := hb1v.mp hown
          have hat_y : AtSrc MI s z qtype cname src i.val y := ⟨hil2, hy.rr, hzr, ⟨hyeq, hsel'⟩⟩
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hown' := (nameIn_owner hat.nameIn)
          obtain ⟨mm, hmm⟩ := hown'
          have hmm' : ∀ a l, responder.resolve.Owner.Staged at_ len = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
              ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
                Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat := by
            intro a l he
            simp only [responder.resolve.Owner.Staged.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact hat
          have _hadd := add_inv MI hlaw hI .Answer le_rfl i _ m hi hmm' (addrRow_low _ (by simp [rank])) h1
          have hm1 := _hadd.moves; have hadd1 := _hadd.on_ok
          have hopen : L.Open .Answer := by
            have _hs16 := hI; obtain ⟨L', hb', -, ho⟩ := _hs16.rows
            rw [built_unique hb hb']; exact ho
          obtain ⟨e1, e2, -, hbadd⟩ := add_built MI hlaw hI.good rp L .Answer i _ m hi hb hopen hmm' h1
          have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr15⟩ := hm1.keeps
                                                      obtain ⟨-, -⟩ := _hr15; rfl
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨I1, hil, y', _hr14⟩ := hadd1 val (branch_cont hcf); obtain ⟨hy', hdl, hat1⟩ := _hr14
            obtain ⟨hil3, y'', hy'', _hr13⟩ := hbadd val (branch_cont hcf); obtain ⟨hb1', -, -⟩ := _hr13
            rw [hy.rr, Option.some.injEq] at hy'; subst hy'
            rw [hy.rr, Option.some.injEq] at hy''; subst hy''
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨nx, hnx, h⟩ := bind_eq_ok h
            obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
            rw [hi1, ok.injEq] at hi2; subst hi2
            have hx : (L.add .Answer { y with «name» := ownerName (.Staged at_ len) y.name m }).an =
                L.an ++ [{ y with «name» := m }] := rfl
            have hk1 := hm1.keeps
            refine ih s1 rp1 nx a1 i1 r s' rp' _ (by rw [hk1.records_len]; omega) I1 hb1'
              (by rw [hzl]; exact hz) (by rw [e1, hrc]) (by rw [e2, haa]) (hat.moves hm1 hlaw)
              (fun st' hst' => ?_) hsv ?_ ?_ ?_ ?_ ?_ ?_ h
            · obtain ⟨st0, _, _, _hr12⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst0, -⟩ := _hr12
              obtain ⟨st'', h'', -, htk⟩ := hm1.keeps.stage hst0
              rw [hst', ok.injEq] at h''; subst h''
              have h1' := hstar st0 hst0
              rw [← htk] at h1'
              exact at_take_mono hm1.staged h1'
            · rw [hx]
              obtain ⟨N, hN, hNx⟩ := hwa
              refine ⟨N ++ [{ y with «name» := m }], by rw [hN, List.append_assoc], fun x hxm => ?_⟩
              rcases List.mem_append.mp hxm with hxm | hxm
              · obtain ⟨j, y0, hj, rfl⟩ := hNx x hxm
                exact ⟨j, y0, hj.keeps hk1, rfl⟩
              · simp only [List.mem_singleton] at hxm
                exact ⟨i.val, y, hat_y.keeps hk1, hxm⟩
            · intro j hj y0 hy0
              rw [hx]
              rcases Nat.lt_or_ge j i.val with hji | hji
              · obtain ⟨x, hxm, hxs⟩ := hdone j hji y0 (hy0.keeps' hk1)
                exact ⟨x, List.mem_append_left _ hxm, hxs⟩
              · have hji' : j = i.val := by omega
                subst hji'
                have e := atSrc_eq (hy0.keeps' hk1) hil2 hy.rr
                subst e
                exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sameRR_refl' _⟩
            · intro h0
              exfalso
              have := iadd_val ha1
              rw [h0] at this
              have h00 : (0#i32 : I32).val = 0 := rfl
              rw [h00] at this
              have h1v : (1#i32 : I32).val = 1 := rfl
              rw [h1v] at this
              omega
            · have := iadd_val ha1
              have h1v : (1#i32 : I32).val = 1 := rfl
              rw [h1v] at this
              omega
            · intro a l hal
              split at hnx
              · rename_i hcn
                simp only [ok.injEq] at hnx; subst hnx
                simp only [Option.some.injEq, Prod.mk.injEq] at hal
                obtain ⟨rfl, rfl⟩ := hal
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcn
                obtain ⟨⟨hk5, hq5⟩, hq255⟩ := hcn
                obtain ⟨tn, htn, htv, ht5⟩ := cname_target hy hI.good.sizes.octets hk5
                have hni := cname_next MI hlaw hI.good i val hil hi y hy.rr hk5 hdl hat1
                obtain ⟨tn', htv', hl', hat'⟩ := hni
                refine ⟨?_, ?_, i.val, ⟨y, tn, hat_y.keeps hk1, ⟨ht5, htn, ?_⟩⟩⟩
                · intro he; apply hq5; apply UScalar.eq_of_val_eq; rw [he]; exact DnsResponderStore.CNAME_val.symm
                · intro he; apply hq255; apply UScalar.eq_of_val_eq; rw [he]; exact ANY_val.symm
                · -- the name the CNAME row's RDATA holds is its target
                  refine ⟨htv, ?_, fun st h => ?_⟩
                  · have hdlen : (Dns.flatRData y.rdata).length = ((recordRows MI s)[i.val]'hil).data_len.val := by
                      have := congrArg List.length hy.flat
                      have hd := hy.data
                      have := hI.good.sizes.octets
                      simp only [Dns.slice, List.length_take, List.length_drop] at *
                      omega
                    rw [← hdlen, htn]; rfl
                  · have := hat1 st h; rw [htn] at this; exact this
              · simp only [ok.injEq] at hnx; subst hnx
                obtain ⟨h5, h255, j, _hr10⟩ := hnext a l hal; obtain ⟨y0, t, hy0, _hr11⟩ := _hr10
                obtain ⟨hy05, hy0t, hn0⟩ := _hr11
                exact ⟨h5, h255, j, ⟨y0, t, hy0.keeps hk1, ⟨hy05, hy0t, hn0.moves hm1 hlaw⟩⟩⟩
            · intro hnxn h5 h255 j hj y0 hy0
              split at hnx
              · simp only [ok.injEq] at hnx; subst hnx; cases hnxn
              · rename_i hcn
                simp only [ok.injEq] at hnx; subst hnx
                rcases Nat.lt_or_ge j i.val with hji | hji
                · exact hnone hnxn h5 h255 j hji y0 (hy0.keeps' hk1)
                · have hji' : j = i.val := by omega
                  subst hji'
                  have e := atSrc_eq (hy0.keeps' hk1) hil2 hy.rr
                  subst e
                  intro h5'
                  apply hcn
                  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
                  refine ⟨⟨?_, ?_⟩, ?_⟩
                  · apply UScalar.eq_of_val_eq; rw [← htyv, h5']; exact DnsResponderStore.CNAME_val.symm
                  · intro he; apply h5; rw [he]; exact DnsResponderStore.CNAME_val
                  · intro he; apply h255; rw [he]; exact ANY_val
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
        · rename_i hown
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          rw [hi1, ok.injEq] at hi2; subst hi2
          have hna : ¬ AtSrc MI s z qtype cname src i.val y := by
            rintro ⟨-, -, -, ⟨he, -⟩⟩
            exact hown (hb1v.mpr he)
          obtain ⟨s1', s2', s3'⟩ := skip hna
          exact ih s rp next added i1 r s' rp' L (by omega) hI hb hz hrc haa hat hstar hsv hwa s1' s2'
            hpos hnext s3' h
      · rename_i hc
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        rw [hi1, ok.injEq] at hi2; subst hi2
        have hna : ¬ AtSrc MI s z qtype cname src i.val y := by
          intro hy0
          obtain ⟨hj0, _, hzr, _hr9⟩ := hy0; obtain ⟨-, hsel⟩ := _hr9
          apply hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
          refine ⟨hzr, ?_⟩
          rcases hsel with hs | ⟨hs, hcn⟩
          · left; exact hbsv.mpr (by rw [← htyv]; exact hs)
          · right; exact ⟨UScalar.eq_of_val_eq (by rw [← htyv, hs]; exact DnsResponderStore.CNAME_val.symm), hcn⟩
        obtain ⟨s1', s2', s3'⟩ := skip hna
        exact ih s rp next added i1 r s' rp' L (by omega) hI hb hz hrc haa hat hstar hsv hwa s1' s2'
          hpos hnext s3' h
    · -- past the last row: as for `zero`
      rename_i hlt
      have hend : ∀ j y, AtSrc MI s z qtype cname src j y → j < i.val := by
        rintro j y ⟨hj, -⟩
        rw [DnsResponderStore.recordRows_length MI (hI.good.toW MI none)] at hj
        have : ¬ i.val < s.records_len.val := by simpa using hlt
        omega
      split at h
      · split at h
        · rename_i had
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hA : AInv MI config held .Answer L.an s rp := by
            have _hs8 := hI; have g := _hs8.good; have d := _hs8.data
            obtain ⟨L', hb', hf, ho⟩ := _hs8.rows
            rw [built_unique hb hb'] at *
            exact {
              good := g,
              data := d,
              rows := ⟨L', hb', hf, ⟨ho, rfl⟩⟩ }
          obtain ⟨hm1, hn1⟩ := negative_ainv MI hlaw hA (by simp [rank]) z hz _ h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨I1, e1, e2, -⟩ := hn1 (branch_cont hcf)
            refine ⟨fun _ => ?_, fun a l hal => (by cases hal)⟩
            have _hs6 := I1; have g1 := _hs6.good; have d1 := _hs6.data
            obtain ⟨L1, hb1, hf1, _hr7⟩ := _hs6.rows; obtain ⟨ho1, ha1⟩ := _hr7
            refine ⟨L1, hb1, AInv.toInv (AInv.mono {
              good := g1,
              data := d1,
              rows := ⟨L1, hb1, hf1, ⟨ho1, ha1⟩⟩ } (by simp [rank])), ⟨e1, by rw [e2, haa], by rw [ha1]; exact hwa.keeps hm1.keeps, ⟨fun j y hy => ?_, fun _ _ j y hy => ?_⟩⟩⟩
            · exact absurd (hy.keeps' hm1.keeps) (hadd had j (hend j y (hy.keeps' hm1.keeps)) y)
            · exact absurd (hy.keeps' hm1.keeps) (hadd had j (hend j y (hy.keeps' hm1.keeps)) y)
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hA : AInv MI config held .Answer L.an s rp := by
            have _hs5 := hI; have g := _hs5.good; have d := _hs5.data
            obtain ⟨L', hb', hf, ho⟩ := _hs5.rows
            rw [built_unique hb hb'] at *
            exact {
              good := g,
              data := d,
              rows := ⟨L', hb', hf, ⟨ho, rfl⟩⟩ }
          obtain ⟨hs1, hn1⟩ := additional_ainv MI hlaw hA h1
          obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
          have hm1 := additional_moves MI hlaw rp.staged.val Ls s rp le_rfl hLs h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨fun _ => ?_, fun a l hal => (by cases hal)⟩
            have _hs3 := hn1 (branch_cont hcf); have g1 := _hs3.good; have d1 := _hs3.data
            obtain ⟨L1, hb1, hf1, _hr4⟩ := _hs3.rows; obtain ⟨ho1, ha1⟩ := _hr4
            obtain ⟨e1, e2, -⟩ := hs1
            refine ⟨L1, hb1, {
              good := g1,
              data := d1,
              rows := ⟨L1, hb1, hf1, ho1⟩ }, ⟨by rw [e1, hrc], by rw [e2, haa], by rw [ha1]; exact hwa.keeps hm1.keeps, ⟨fun j y hy => ?_, fun h5 h255 j y hy => ?_⟩⟩⟩
            · rw [ha1]; exact hdone j (hend j y (hy.keeps' hm1.keeps)) y (hy.keeps' hm1.keeps)
            · exact hnone rfl h5 h255 j (hend j y (hy.keeps' hm1.keeps)) y (hy.keeps' hm1.keeps)
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
      · rename_i pp
        obtain ⟨pa, pl⟩ := pp
        have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
          simpa using h
        obtain ⟨rfl, rfl, rfl⟩ := h'
        refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
        simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        obtain ⟨h5, h255, j, _hr1⟩ := hnext _ _ rfl; obtain ⟨y, t, hy, _hr2⟩ := _hr1
        obtain ⟨hy5, hyt, hn⟩ := _hr2
        exact ⟨t, L, hn, ⟨hI, hb, hrc, ⟨haa, hwa, fun j' y' hy' => hdone j' (hend j' y' hy') y' hy', ⟨h5, h255, j, ⟨y, hy, hy5, hyt⟩⟩⟩⟩⟩

/-! ## NXDOMAIN -/

/-- `nxdomain` completing the answer: NXDOMAIN with the zone's SOA in the
authority section, the AA flag and the answer section as they were (RFC
2308 2.1, RFC 1034 4.3.2 step 3c), or the name handed back to the caller
(`Step::Missing`). -/
theorem nxdomain_spec (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → AInv MI config held .Authority A s' rp' ∧ rp'.rcode = responder.write.NXDOMAIN ∧
      rp'.aa = rp.aa) ∧ (∀ a l, r ≠ .Ok (.Next a l)) := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  have tail : ∀ (rp0 : responder.write.Reply), AInv MI config held .Answer A s rp0 → ∀ {r1 s1 rp1},
      responder.resolve.Server.negative MI s rp0 z responder.write.NXDOMAIN = ok (r1, s1, rp1) →
      ∀ {res}, (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok responder.resolve.Step.Done, s1, rp1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            responder.resolve.Step (core.convert.FromSame responder.resolve.Full) residual
          ok (r1, s1, rp1)) = ok res →
        (res.1 = .Ok .Done → AInv MI config held .Authority A res.2.1 res.2.2 ∧
          res.2.2.rcode = responder.write.NXDOMAIN ∧ res.2.2.aa = rp0.aa) ∧
        (∀ a l, res.1 ≠ .Ok (.Next a l)) := by
    intro rp0 hI0 r1 s1 rp1 h1 res h
    obtain ⟨-, hn1⟩ := negative_ainv MI hlaw hI0 (by simp [rank]) z hz _ h1
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq] at h; subst h
      obtain ⟨I1, e1, e2, -⟩ := hn1 (branch_cont hcf)
      exact ⟨fun _ => ⟨I1, e1, e2⟩, fun a l h => (by cases h)⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq] at h; subst h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  split at h
  · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact tail _ (hI.head rp.rcode rp.aa true) h1 h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact tail _ hI h1 h

end DnsResponderLookupNegative

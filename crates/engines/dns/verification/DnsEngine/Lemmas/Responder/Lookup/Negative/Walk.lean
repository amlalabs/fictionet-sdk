import DnsEngine.Effect.Responder.Resolve.Wildcard
import DnsEngine.Effect.Responder.Resolve.Follow
import DnsEngine.Effect.Responder.Resolve.OneName
import DnsEngine.Effect.Responder.Resolve.Nxdomain
import DnsEngine.Effect.Responder.Resolve.Selects
import DnsEngine.Lemmas.Responder.Lookup.Negative.Base
import DnsEngine.Lemmas.Responder.Names.Selects

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt

namespace DnsResponderLookupNegative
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

theorem follow_walk_follows (MI : responder.Memory M Z R B O S X) (ask : responder.Ask) (turns : Usize) :
    ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) (first : Bool)
      (turn : Usize) res s' rp',
      DnsEffect.Responder.Resolve.Follow.Walk MI ask turns s rp at_ len first turn res s' rp' →
      res = .Ok .Done → Follows MI ask s rp at_ len first s' rp' := by
  intro s rp at_ len first turn res s' rp' w
  induction w with
  | next lt one step rest ih => intro hres; exact Follows.next one (ih hres)
  | done lt one => intro _; exact Follows.done one
  | missing lt one => intro hres; cases hres
  | full lt one => intro hres; cases hres
  | out past => intro hres; cases hres

/-- A completed answer is a `Follows` from the question's name. -/
theorem follow_follows (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (ask : responder.Ask) {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.follow MI s rp ask = ok (.Ok .Done, s', rp')) :
    Follows MI ask s rp 0#usize rp.qname_len true s' rp' := by
  cases (DnsEffect.Responder.Resolve.follow_effect MI s rp ask _ s' rp').mp h with
  | mk view turns_ walk => exact follow_walk_follows MI ask _ _ _ _ _ _ _ _ _ _ walk rfl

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
  have run := (DnsEffect.Responder.Resolve.one_name_effect MI s rp at_ len first ask r s' rp').mp h
  have aa_eq : DnsEffect.Responder.Resolve.aaOf first rp = (first || rp.aa) := by
    cases first <;> rfl
  have nl : ∀ {b : Bool}, responder.resolve.Server.followed MI s rp at_ = ok b →
      DnsEffect.Responder.Resolve.loopB first b = false →
      first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false := by
    intro b hb hn
    cases first <;> cases b <;> simp_all [DnsEffect.Responder.Resolve.loopB]
  cases run with
  | @loop b followed isLoop =>
    simp only [core.result.Result.Ok.injEq] at hv; subst hv
    have hf : first = false := by cases first <;> simp_all [DnsEffect.Responder.Resolve.loopB]
    have hbt : b = true := by cases b <;> simp_all [DnsEffect.Responder.Resolve.loopB]
    subst hbt
    exact OneName.loop hf followed
  | outsideFirst look isFirst outside =>
    simp only [core.result.Result.Ok.injEq] at hv; subst hv
    cases look with
    | mk followed noLoop view best => exact OneName.outsideFirst isFirst view best outside
  | outsideLater look notFirst =>
    simp only [core.result.Result.Ok.injEq] at hv; subst hv
    cases look with
    | @mk b st zone followed noLoop view best =>
      have hbf : b = false := by
        subst notFirst; cases b <;> simp_all [DnsEffect.Responder.Resolve.loopB]
      subst hbf
      exact OneName.outsideLater notFirst followed view best
  | node zoned exists_ node =>
    subst hv
    rw [aa_eq] at node
    cases zoned with
    | mk look ds cut =>
      cases look with
      | mk followed noLoop view best => exact OneName.node (nl followed noLoop) view best ds cut exists_ node
  | @nodata st z r0 s1 rp1 zoned noData held neg =>
    rw [aa_eq] at neg
    cases r0 with
    | Err e => cases hv
    | Ok u =>
      cases u
      simp only [DnsEffect.Responder.Resolve.doneOr, core.result.Result.Ok.injEq] at hv; subst hv
      cases zoned with
      | mk look ds cut =>
        cases look with
        | mk followed noLoop view best =>
          exact OneName.ent (nl followed noLoop) view best ds cut noData held neg
  | absent zoned noData notHeld noDname absent =>
    subst hv
    rw [aa_eq] at absent
    cases zoned with
    | mk look ds cut =>
      cases look with
      | mk followed noLoop view best =>
        exact OneName.absent (nl followed noLoop) view best ds cut noData notHeld noDname absent
  | dname zoned noData notHeld above dname =>
    subst hv
    rw [aa_eq] at dname
    cases zoned with
    | mk look ds cut =>
      cases look with
      | mk followed noLoop view best =>
        exact OneName.dname (nl followed noLoop) view best ds cut noData notHeld above dname
  | dsAtCut zoned atCut isDs node =>
    subst hv
    rw [aa_eq] at node
    simp only [Bool.and_eq_true, decide_eq_true_eq] at isDs
    obtain ⟨hq, rfl⟩ := isDs
    cases zoned with
    | mk look ds cut =>
      cases look with
      | mk followed noLoop view best => exact OneName.dsNode (nl followed noLoop) view best ds cut atCut hq node
  | @referral st z c b r0 s1 rp1 zoned atCut notDs ref =>
    have hc' : ¬ (rp.qtype = responder.store.DS ∧ b = true) := by
      intro hc; rw [hc.1, hc.2] at notDs; simp at notDs
    cases r0 with
    | Err e => cases hv
    | Ok u =>
      cases u
      simp only [DnsEffect.Responder.Resolve.doneOr, core.result.Result.Ok.injEq] at hv; subst hv
      cases zoned with
      | mk look ds cut =>
        cases look with
        | mk followed noLoop view best =>
          exact OneName.referral (nl followed noLoop) view best ds cut atCut hc' ref

/-! ## The wildcard's rows -/

/-- The stage holds the valid name `n` at `a`, of `l` octets, inside the
staged octets. -/
def NameIs (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (a l : Usize) (n : Dns.Name) : Prop :=
  n.Valid ∧ l.val = n.flat.length ∧
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val n.flat

/-- The stage arena reads as a slice. -/
theorem stage_ref_ok {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) :
    ∃ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st := by
  obtain ⟨st, back, hL⟩ := hlaw.stage s.arenas.stage
  exact ⟨st, hL.as_ref⟩

theorem NameIs.moves {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {a l : Usize} {n : Dns.Name} (h : NameIs MI s rp a l n)
    (hm : Moves MI rp.staged.val s rp s' rp') (hlaw : DnsResponderArena.MemoryLawful MI) :
    NameIs MI s' rp' a l n := by
  obtain ⟨hv, hl, hat⟩ := h
  refine ⟨hv, hl, fun st' h' => ?_⟩
  obtain ⟨st, hst⟩ := stage_ref_ok hlaw s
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
structure AtSrc (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (qtype : U16) (cname : Bool) (src : Dns.Name) (j : Nat) (y : Dns.RR) : Prop where
  lt : j < (recordRows MI s).length
  rr : rrOf (octetsOf MI s) ((recordRows MI s)[j]'lt) = some y
  zone : ((recordRows MI s)[j]'lt).zone = z
  owner : Dns.Name.Equiv y.name src
  sel : Dns.QuestionSelectsType qtype.val y.type.val ∨ (y.type.val = Dns.RRType.cname ∧ cname = true)

/-- A wildcard source RR is an RR of its zone. -/
theorem AtSrc.mem_zone {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {z : Usize}
    {qtype : U16} {cname : Bool} {src : Dns.Name} {j : Nat} {y : Dns.RR} (h : AtSrc MI s z qtype cname src j y) :
    y ∈ zoneRRs MI s z.val :=
  (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, h.lt, by rw [h.zone], h.rr⟩

theorem AtSrc.keeps {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (hk : Keeps MI k s s') {z : Usize} {qtype : U16} {cname : Bool} {src : Dns.Name} {j : Nat} {y : Dns.RR}
    (h : AtSrc MI s z qtype cname src j y) : AtSrc MI s' z qtype cname src j y := by
  obtain ⟨t, t2, rfl, -⟩ := hk
  exact { lt := h.lt, rr := h.rr, zone := h.zone, owner := h.owner, sel := h.sel }

theorem AtSrc.keeps' {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (hk : Keeps MI k s s') {z : Usize} {qtype : U16} {cname : Bool} {src : Dns.Name} {j : Nat} {y : Dns.RR}
    (h : AtSrc MI s' z qtype cname src j y) : AtSrc MI s z qtype cname src j y := by
  obtain ⟨t, t2, rfl, -⟩ := hk
  exact { lt := h.lt, rr := h.rr, zone := h.zone, owner := h.owner, sel := h.sel }

theorem atSrc_eq {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {z : Usize}
    {qtype : U16} {cname : Bool} {src : Dns.Name} {j : Nat} {y y' : Dns.RR} (h : AtSrc MI s z qtype cname src j y)
    (hj : j < (recordRows MI s).length) (hy : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y') :
    y = y' := by
  have hr := h.rr
  rw [hy] at hr
  exact (Option.some.inj hr).symm

theorem iadd_val {ty} {x y z : IScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := IScalar.add_equiv x y; simp only [h] at this; exact this.2.1

theorem ANY_val : responder.resolve.ANY.val = 255 := DnsEffect.Responder.Resolve.ANY_val

/-- The answer section is `A0` and then RRs of rows `wildcard` answers from,
with the name `m` as owner. -/
def WildAn (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (qtype : U16) (cname : Bool) (src m : Dns.Name) (A0 an : List Dns.RR) : Prop :=
  ∃ N, an = A0 ++ N ∧ ∀ x ∈ N, ∃ j y, AtSrc MI s z qtype cname src j y ∧ x = { y with «name» := m }

theorem WildAn.keeps {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (hk : Keeps MI k s s') {z : Usize} {qtype : U16} {cname : Bool} {src m : Dns.Name} {A0 an : List Dns.RR}
    (h : WildAn MI s z qtype cname src m A0 an) : WildAn MI s' z qtype cname src m A0 an := by
  obtain ⟨N, hN, hx⟩ := h
  refine ⟨N, hN, fun x hx' => ?_⟩
  obtain ⟨j, y, ha, he⟩ := hx x hx'
  exact ⟨j, y, ha.keeps hk, he⟩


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
  have tail : ∀ (rp0 : responder.write.Reply), AInv MI config held .Answer A s rp0 → ∀ {r1 s1 rp1},
      responder.resolve.Server.negative MI s rp0 z responder.write.NXDOMAIN = ok (r1, s1, rp1) →
      (DnsEffect.Responder.Resolve.doneOr r1 = .Ok .Done → AInv MI config held .Authority A s1 rp1 ∧
        rp1.rcode = responder.write.NXDOMAIN ∧ rp1.aa = rp0.aa) ∧
      (∀ a l, DnsEffect.Responder.Resolve.doneOr r1 ≠ .Ok (.Next a l)) := by
    intro rp0 hI0 r1 s1 rp1 h1
    obtain ⟨-, hn1⟩ := negative_ainv MI hlaw hI0 (by simp [rank]) z hz _ h1
    cases r1 with
    | Ok u =>
      cases u
      obtain ⟨I1, e1, e2, -⟩ := hn1 rfl
      exact ⟨fun _ => ⟨I1, e1, e2⟩, fun a l h => (by cases h)⟩
    | Err e => exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  cases (DnsEffect.Responder.Resolve.nxdomain_effect MI s rp z at_ len ask r s' rp').mp h with
  | blocked view isBlocked neg => exact tail _ (hI.head rp.rcode rp.aa true) neg
  | missing view notBlocked asks => exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  | negative view notBlocked never neg => exact tail _ hI neg

/-- Row `j` of zone `z` is a CNAME `wildcard` answers from, with target `t`. -/
structure CnameRow (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (qtype : U16) (cname : Bool) (src : Dns.Name) (j : Nat) (y : Dns.RR) (t : Dns.Name) : Prop where
  atSrc : AtSrc MI s z qtype cname src j y
  isCname : y.type.val = 5
  target : y.rdata = .cname t

/-- A CNAME row `wildcard` answers from whose target is the name at `a`,
`l` octets long, in the stage. -/
structure NextRow (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (z : Usize) (qtype : U16) (cname : Bool) (src : Dns.Name) (a l : Usize)
    (j : Nat) (y : Dns.RR) (t : Dns.Name) : Prop where
  row : CnameRow MI s z qtype cname src j y t
  nameAt : NameIs MI s rp a l t

/-- The name `wildcard` goes on to: the QTYPE is neither CNAME nor `*`, and
the name is a CNAME's target the wildcard answered from. -/
structure NextAt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (z : Usize) (qtype wanted : U16) (cname : Bool) (src : Dns.Name) (a l : Usize) :
    Prop where
  ne_cname : qtype.val ≠ 5
  ne_any : qtype.val ≠ 255
  target : ∃ j y t, NextRow MI s rp z wanted cname src a l j y t

/-- `wildcard` completed the answer (`Step::Done`): the reply's rows `L`. -/
structure WildDone (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (z : Usize) (qtype wanted : U16) (cname : Bool) (src m : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (L : Secs) : Prop where
  built : Built MI s rp L
  inv : Inv MI config held .Extra s rp
  rcode : rp.rcode = responder.write.NOERROR
  aa : rp.aa = aa0
  wildAn : WildAn MI s z wanted cname src m A0 L.an
  covered : ∀ j y, AtSrc MI s z wanted cname src j y → ∃ x ∈ L.an, Dns.SameRR x { y with «name» := m }
  noCname : qtype.val ≠ 5 → qtype.val ≠ 255 → ∀ j y, AtSrc MI s z wanted cname src j y → y.type.val ≠ 5

/-- `wildcard` goes on to the name `t` at `a` (`Step::Next`): the reply's rows `L`. -/
structure WildNext (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (z : Usize) (qtype wanted : U16) (cname : Bool) (src m : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (a l : Usize) (t : Dns.Name)
    (L : Secs) : Prop where
  nameAt : NameIs MI s rp a l t
  inv : Inv MI config held .Answer s rp
  built : Built MI s rp L
  rcode : rp.rcode = responder.write.NOERROR
  aa : rp.aa = aa0
  wildAn : WildAn MI s z wanted cname src m A0 L.an
  covered : ∀ j y, AtSrc MI s z wanted cname src j y → ∃ x ∈ L.an, Dns.SameRR x { y with «name» := m }
  ne_cname : qtype.val ≠ 5
  ne_any : qtype.val ≠ 255
  row : ∃ j y, CnameRow MI s z wanted cname src j y t

/-- `wildcard`'s walk: every row of zone `z` at the wildcard's name `src`
whose TYPE `wanted` selects, and its CNAME, with the name `m` as owner
(RFC 4592 3.3.1: "set the owner of the RR to be QNAME"); then the CNAME's
target when the QTYPE is neither CNAME nor `*`, NODATA with the SOA when
there is no such row, the additional addresses otherwise. -/
theorem wildcard_walk_spec (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype wanted : U16) (cname : Bool)
    (m src : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool) :
    ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp' (L : Secs),
      Inv MI config held .Answer s rp → Built MI s rp L →
      z.val < s.zones_len.val → rp.rcode = responder.write.NOERROR → rp.aa = aa0 →
      NameIs MI s rp at_ len m → (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) star.val src.flat) → src.Valid →
      WildAn MI s z wanted cname src m A0 L.an →
      (∀ j, j < i.val → ∀ y, AtSrc MI s z wanted cname src j y → ∃ x ∈ L.an, Dns.SameRR x { y with «name» := m }) →
      (added = 0#i32 → ∀ j, j < i.val → ∀ y, ¬ AtSrc MI s z wanted cname src j y) → 0 ≤ added.val →
      (∀ a l, next = some (a, l) → NextAt MI s rp z qtype wanted cname src a l) →
      (next = none → qtype.val ≠ 5 → qtype.val ≠ 255 → ∀ j, j < i.val → ∀ y, AtSrc MI s z wanted cname src j y →
        y.type.val ≠ 5) →
      DnsEffect.Responder.Resolve.Wildcard.Walk MI z at_ len star qtype wanted cname s rp next added i r s' rp' →
      (r = .Ok .Done → ∃ L', WildDone MI config held z qtype wanted cname src m A0 aa0 s' rp' L') ∧
      (∀ a l, r = .Ok (.Next a l) → ∃ t L', WildNext MI config held z qtype wanted cname src m A0 aa0 s' rp' a l t L') := by
  intro s rp next added i r s' rp' L hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone w
  revert hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone
  induction w generalizing L with
  | @pass s s' rp rp' next added i i1 row res cell step wrest ih =>
    intro hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone
    have hgw := hI.good.toW MI none
    -- a row not taken: the invariant moves to the next row
    have skip : ∀ (hil2 : i.val < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil2) = some y →
        ¬ AtSrc MI s z wanted cname src i.val y →
        (∀ j, j < i1.val → ∀ y', AtSrc MI s z wanted cname src j y' → ∃ x ∈ L.an, Dns.SameRR x { y' with «name» := m }) ∧
        (added = 0#i32 → ∀ j, j < i1.val → ∀ y', ¬ AtSrc MI s z wanted cname src j y') ∧
        (next = none → qtype.val ≠ 5 → qtype.val ≠ 255 → ∀ j, j < i1.val → ∀ y', AtSrc MI s z wanted cname src j y' →
          y'.type.val ≠ 5) := by
      intro hil2 y hyr hna
      have hsame : ∀ j, j < i1.val → ∀ y', AtSrc MI s z wanted cname src j y' → j < i.val := by
        intro j hj y' hy'
        rcases Nat.lt_or_ge j i.val with h' | h'
        · exact h'
        · exfalso
          have hji : j = i.val := by omega
          subst hji
          have e := atSrc_eq hy' hil2 hyr
          subst e
          exact hna hy'
      exact ⟨fun j hj y' hy' => hdone j (hsame j hj y' hy') y' hy',
        fun h0 j hj y' hy' => hadd h0 j (hsame j hj y' hy') y' hy',
        fun h1 h2 h3 j hj y' hy' => hnone h1 h2 h3 j (hsame j hj y' hy') y' hy'⟩
    cases cell with
    | untaken lt read selects untaken =>
      obtain ⟨hil2, y, hrec, hy⟩ := DnsResponderStore.row_view MI hlaw hgw i lt
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨bs', hbs', hbsv⟩ := DnsResponderNames.selects_rfc wanted ((recordRows MI s)[i.val]'hil2).kind
      rw [hbs', ok.injEq] at selects; subst selects
      obtain ⟨hty, hcl, -⟩ := DnsResponderStore.rrOf_fields hy.rr
      have htyv : y.type.val = ((recordRows MI s)[i.val]'hil2).kind.val := by rw [hty]; rfl
      have hna : ¬ AtSrc MI s z wanted cname src i.val y := by
        intro hy0
        have hzr := hy0.zone; have hsel := hy0.sel
        have hc : DnsEffect.Responder.Resolve.takesB ((recordRows MI s)[i.val]'hil2) z bs' cname = true := by
          simp only [DnsEffect.Responder.Resolve.takesB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
          refine ⟨hzr, ?_⟩
          rcases hsel with hs | ⟨hs, hcn⟩
          · left; exact hbsv.mpr (by rw [← htyv]; exact hs)
          · right; exact ⟨UScalar.eq_of_val_eq (by rw [← htyv, hs]; exact DnsResponderStore.CNAME_val.symm), hcn⟩
        rw [untaken] at hc; cases hc
      obtain ⟨s1', s2', s3'⟩ := skip hil2 y hy.rr hna
      exact ih L hI hb hz hrc haa hat hstar hsv hwa s1' s2' hpos hnext s3'
    | taken lt read selects taken octets view owner =>
      obtain ⟨hil2, y, hrec, hy⟩ := DnsResponderStore.row_view MI hlaw hgw i lt
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      rw [hoc', ok.injEq] at octets; subst octets
      obtain ⟨rest, hrest⟩ := drop_of_at (hstar _ view)
      obtain ⟨b1, hb1, hb1v⟩ := DnsEngineNames.zones_same_name_rfc oc' _ _ star y.name src _ _
        hy.owner.1 hsv (DnsResponderStore.drop_of_nameAt oc' hov hy.owner) hrest
      rw [hb1, ok.injEq] at owner; subst owner
      have hna : ¬ AtSrc MI s z wanted cname src i.val y := by
        intro hy0
        exact Bool.false_ne_true (hb1v.mpr hy0.owner)
      obtain ⟨s1', s2', s3'⟩ := skip hil2 y hy.rr hna
      exact ih L hI hb hz hrc haa hat hstar hsv hwa s1' s2' hpos hnext s3'
  | @added s s1 s' rp rp1 rp' next added added1 i i1 d row res cell add count step wrest ih =>
    intro hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone
    have hgw := hI.good.toW MI none
    cases cell with
    | taken hi read selects taken octets view owner =>
      obtain ⟨hil2, y, hrec, hy⟩ := DnsResponderStore.row_view MI hlaw hgw i hi
      rw [hrec, ok.injEq] at read; subst read
      obtain ⟨bs', hbs', hbsv⟩ := DnsResponderNames.selects_rfc wanted ((recordRows MI s)[i.val]'hil2).kind
      rw [hbs', ok.injEq] at selects; subst selects
      obtain ⟨hty, hcl, -⟩ := DnsResponderStore.rrOf_fields hy.rr
      have htyv : y.type.val = ((recordRows MI s)[i.val]'hil2).kind.val := by rw [hty]; rfl
      simp only [DnsEffect.Responder.Resolve.takesB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at taken
      obtain ⟨hzr, hsel⟩ := taken
      obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      rw [hoc', ok.injEq] at octets; subst octets
      obtain ⟨rest, hrest⟩ := drop_of_at (hstar _ view)
      obtain ⟨b1, hb1, hb1v⟩ := DnsEngineNames.zones_same_name_rfc oc' _ _ star y.name src _ _
        hy.owner.1 hsv (DnsResponderStore.drop_of_nameAt oc' hov hy.owner) hrest
      rw [hb1, ok.injEq] at owner; subst owner
      have hsel' : Dns.QuestionSelectsType wanted.val y.type.val ∨
          (y.type.val = Dns.RRType.cname ∧ cname = true) := by
        rcases hsel with hs | ⟨hs, hcn⟩
        · left; rw [htyv]; exact hbsv.mp hs
        · right; exact ⟨by rw [htyv, hs]; exact DnsResponderStore.CNAME_val, hcn⟩
      -- the row is the wildcard's: added with the name as owner
      have hyeq : Dns.Name.Equiv y.name src := hb1v.mp rfl
      have hat_y : AtSrc MI s z wanted cname src i.val y :=
        { lt := hil2, rr := hy.rr, zone := hzr, owner := hyeq, sel := hsel' }
      have hmm' : ∀ a l, responder.resolve.Owner.Staged at_ len = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
          ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
            Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat := by
        intro a l he
        simp only [responder.resolve.Owner.Staged.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hat
      have _hadd := add_inv MI hlaw hI .Answer le_rfl i _ m hi hmm' (addrRow_low _ (by simp [rank])) add
      have hm1 := _hadd.moves; have hadd1 := _hadd.on_ok
      have hopen : L.Open .Answer := by
        obtain ⟨L', hR411⟩ := hI.rows; have hb' := hR411.built; have ho := hR411.isOpen
        rw [built_unique hb hb']; exact ho
      have hAB21 := add_built MI hlaw hI.good rp L .Answer i _ m hi hb hopen hmm' add
      have e1 := hAB21.rcode; have e2 := hAB21.aa; have hbadd := hAB21.on_ok
      have hzl : s1.zones_len = s.zones_len := DnsResponderLookupBuilt.Keeps.zones_len hm1.keeps
      obtain ⟨I1, hex⟩ := hadd1 d rfl
      match hex with
      | .mk (hil := hil) (y := y') (rr := hy') (data_end := hdl) (data_at := hat1) =>
      obtain ⟨hil3, y'', hAA22⟩ := hbadd d rfl; have hy'' := hAA22.rr
      have hb1' : Built MI s1 rp1 (L.add .Answer { y'' with «name» := ownerName (.Staged at_ len) y''.name m }) :=
        hAA22.built
      rw [hy.rr, Option.some.injEq] at hy'; subst hy'
      rw [hy.rr, Option.some.injEq] at hy''; subst hy''
      have hx : (L.add .Answer { y with «name» := ownerName (.Staged at_ len) y.name m }).an =
          L.an ++ [{ y with «name» := m }] := rfl
      have hk1 := hm1.keeps
      have h1v : (1#i32 : I32).val = 1 := rfl
      refine ih _ I1 hb1'
        (by rw [hzl]; exact hz) (by rw [e1, hrc]) (by rw [e2, haa]) (hat.moves hm1 hlaw)
        (fun st' hst' => ?_) hsv ?_ ?_ ?_ ?_ ?_ ?_
      · obtain ⟨st0, hst0⟩ := stage_ref_ok hlaw s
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
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), DnsResponderStore.sameRR_refl _⟩
      · intro h0
        exfalso
        have h00 : (0#i32 : I32).val = 0 := rfl
        rw [h0, h00] at count
        omega
      · omega
      · intro a l hal
        unfold DnsEffect.Responder.Resolve.nextOf at hal
        split at hal
        · rename_i hcn
          simp only [Option.some.injEq, Prod.mk.injEq] at hal
          obtain ⟨rfl, rfl⟩ := hal
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcn
          obtain ⟨⟨hk5, hq5⟩, hq255⟩ := hcn
          obtain ⟨tn, htn, htv, ht5⟩ := cname_target hy hI.good.sizes.octets hk5
          have hni := cname_next MI hlaw hI.good i d hil hi y hy.rr hk5 hdl hat1
          obtain ⟨tn', htv', hl', hat'⟩ := hni
          refine {
            ne_cname := ?_, ne_any := ?_,
            target := ⟨i.val, y, tn, {
              row := { atSrc := hat_y.keeps hk1, isCname := ht5, target := htn },
              nameAt := ?_ }⟩ }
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
        · have hn := hnext a l hal
          obtain ⟨j, y0, t, nr⟩ := hn.target
          exact {
            ne_cname := hn.ne_cname, ne_any := hn.ne_any,
            target := ⟨j, y0, t, {
              row := { atSrc := nr.row.atSrc.keeps hk1, isCname := nr.row.isCname, target := nr.row.target },
              nameAt := nr.nameAt.moves hm1 hlaw }⟩ }
      · intro hnxn h5 h255 j hj y0 hy0
        unfold DnsEffect.Responder.Resolve.nextOf at hnxn
        split at hnxn
        · cases hnxn
        · rename_i hcn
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
  | full cell add =>
    intro hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone
    exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  | @follow s rp added i t l past =>
    intro hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone
    have hend : ∀ j y, AtSrc MI s z wanted cname src j y → j < i.val := by
      rintro j y ⟨hj, -⟩
      rw [DnsResponderStore.recordRows_length MI (hI.good.toW MI none)] at hj; omega
    refine ⟨fun h => (by cases h), fun a l' hal => ?_⟩
    simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    have hn := hnext _ _ rfl
    obtain ⟨j, y, t', nr⟩ := hn.target
    exact ⟨t', L, {
      nameAt := nr.nameAt, inv := hI, built := hb, rcode := hrc, aa := haa, wildAn := hwa,
      covered := fun j' y' hy' => hdone j' (hend j' y' hy') y' hy', ne_cname := hn.ne_cname,
      ne_any := hn.ne_any, row := ⟨j, y, nr.row⟩ }⟩
  | @nodata s s1 rp rp1 i r0 past neg =>
    intro hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone
    have hend : ∀ j y, AtSrc MI s z wanted cname src j y → j < i.val := by
      rintro j y ⟨hj, -⟩
      rw [DnsResponderStore.recordRows_length MI (hI.good.toW MI none)] at hj; omega
    have hA : AInv MI config held .Answer L.an s rp := by
      have g := hI.good; have d := hI.data
      obtain ⟨L', hR412⟩ := hI.rows; have hb' := hR412.built; have hf := hR412.allFrom; have ho := hR412.isOpen
      rw [built_unique hb hb'] at *
      exact AInv.ofRows g d { built := hb', allFrom := hf, isOpen := ho, an := rfl }
    obtain ⟨hm1, hn1⟩ := negative_ainv MI hlaw hA (by simp [rank]) z hz _ neg
    cases r0 with
    | Err e => exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
    | Ok u =>
      cases u
      refine ⟨fun _ => ?_, fun a l hal => (by cases hal)⟩
      obtain ⟨I1, e1, e2, -⟩ := hn1 rfl
      obtain ⟨L1, r1⟩ := I1.rows
      exact ⟨L1, {
        built := r1.built, inv := AInv.toInv (AInv.mono I1 (by simp [rank])), rcode := e1,
        aa := by rw [e2, haa], wildAn := by rw [r1.an]; exact hwa.keeps hm1.keeps,
        covered := fun j y hy => absurd (hy.keeps' hm1.keeps) (hadd rfl j (hend j y (hy.keeps' hm1.keeps)) y),
        noCname := fun _ _ j y hy =>
          absurd (hy.keeps' hm1.keeps) (hadd rfl j (hend j y (hy.keeps' hm1.keeps)) y) }⟩
  | @answered s s1 rp rp1 added i r0 past some addl =>
    intro hI hb hz hrc haa hat hstar hsv hwa hdone hadd hpos hnext hnone
    have hend : ∀ j y, AtSrc MI s z wanted cname src j y → j < i.val := by
      rintro j y ⟨hj, -⟩
      rw [DnsResponderStore.recordRows_length MI (hI.good.toW MI none)] at hj; omega
    have hA : AInv MI config held .Answer L.an s rp := by
      have g := hI.good; have d := hI.data
      obtain ⟨L', hR413⟩ := hI.rows; have hb' := hR413.built; have hf := hR413.allFrom; have ho := hR413.isOpen
      rw [built_unique hb hb'] at *
      exact AInv.ofRows g d { built := hb', allFrom := hf, isOpen := ho, an := rfl }
    obtain ⟨hs1, hn1⟩ := additional_ainv MI hlaw hA addl
    obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
    have hm1 := additional_moves MI hlaw rp.staged.val Ls s rp le_rfl hLs addl
    cases r0 with
    | Err e => exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
    | Ok u =>
      cases u
      refine ⟨fun _ => ?_, fun a l hal => (by cases hal)⟩
      have I1 := hn1 rfl
      obtain ⟨L1, r1⟩ := I1.rows
      obtain ⟨e1, e2, -⟩ := hs1
      exact ⟨L1, {
        built := r1.built, inv := I1.toInv, rcode := by rw [e1, hrc], aa := by rw [e2, haa],
        wildAn := by rw [r1.an]; exact hwa.keeps hm1.keeps,
        covered := fun j y hy => by
          rw [r1.an]; exact hdone j (hend j y (hy.keeps' hm1.keeps)) y (hy.keeps' hm1.keeps),
        noCname := fun h5 h255 j y hy =>
          hnone rfl h5 h255 j (hend j y (hy.keeps' hm1.keeps)) y (hy.keeps' hm1.keeps) }⟩

end DnsResponderLookupNegative

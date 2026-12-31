import DnsEngine.Lemmas.Responder.Lookup.Negative.Walk
import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname
import DnsEngine.Effect.Responder.Resolve.Closest
import DnsEngine.Effect.Responder.Resolve.Absent
import DnsEngine.Effect.Responder.Resolve.Wildcard
import DnsEngine.Effect.Responder.Resolve.Negative
import DnsEngine.Effect.Responder.Resolve.Be32
import DnsEngine.Effect.Zones.NameEnd

/-! # A name the zone does not hold: the closest encloser and its wildcard

`Server::absent` walks up from a name the zone does not hold, label by label,
to the first ancestor that exists (the closest encloser, RFC 4592 2.2.1), and
answers from the wildcard below it, or with NXDOMAIN when there is none (RFC
1034 4.3.2 step 3c, 4.3.3).

* `absent_finds`: `absent` stops at the closest encloser, stages `*` before
  it, which is the spec's wildcard source `*.<m.drop k>`, and runs `wildcard`
  when the zone holds it, `nxdomain` otherwise.
* `absent_spec`: the same against the zone's spec names: the wildcard
  answers exactly when the name has a `WildcardSource`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupNegative

namespace DnsResponderLookupAbsent


variable {M Z R B O S X : Type}

/-! ## What the branches give -/

/-- What `wildcard` gives for the name `m` from the wildcard name `src` of
zone `z` (the conclusion of `wildcard_walk_spec`): on `Done`, the answer
section `A0` and the RRs of the rows at `src` the QTYPE selects, and their
CNAME, each with `m` as owner, NOERROR and AA kept; on `Next`, the same and
the CNAME's target. -/
def WildOut (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (z : Usize) (qtype wanted : U16) (cname : Bool) (src m : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool)
    (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (r = .Ok .Done → ∃ L', WildDone MI config held z qtype wanted cname src m A0 aa0 s' rp' L') ∧
  (∀ a l, r = .Ok (.Next a l) → ∃ t L', WildNext MI config held z qtype wanted cname src m A0 aa0 s' rp' a l t L')

/-- `WildOut` with the TYPE `answered_type` picked and the CNAME switch
`wildcard` computes at the wildcard name `src`: true exactly when no RRset of
the picked TYPE beside a CNAME is at `src` (`beside_answers`, RFC 4592 3.3.3
with RFC 1034 4.3.2 step 3a "Otherwise"). -/
def WildC (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (any : responder.write.AnyAnswer)
    (src m : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool)
    (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  ∃ wanted cname,
    DnsResponderLookupExact.AnsweredSpec (zoneRRs MI s z.val) qtype any src wanted ∧
    (cname = true ↔ ¬ DnsResponderLookupExact.BesideAt (recordRows MI s) (octetsOf MI s) z wanted src) ∧
    WildOut MI config held z qtype wanted cname src m A0 aa0 r s' rp'

/-- With the switch `WildC` gives, no row `wildcard` answers from at `src`
means none of a TYPE the QTYPE selects nor a CNAME: with the switch off, a
QTYPE RRset is at `src`. -/
theorem noAtSrc_true {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {z : Usize}
    {qtype : U16} {cn : Bool} {src : Dns.Name}
    (hcn : cn = true ↔ ¬ DnsResponderLookupExact.BesideAt (recordRows MI s) (octetsOf MI s) z qtype src)
    (h : ∀ j y, ¬ AtSrc MI s z qtype cn src j y) : ∀ j y, ¬ AtSrc MI s z qtype true src j y := by
  cases hc : cn
  · intro j y _
    have hB : DnsResponderLookupExact.BesideAt (recordRows MI s) (octetsOf MI s) z qtype src :=
      Classical.byContradiction fun hnb => by have := hcn.mpr hnb; rw [hc] at this; cases this
    obtain ⟨_, r, hr, _hr13⟩ := hB; obtain ⟨y', hy', hrz, _hr14⟩ := _hr13; obtain ⟨hrk, hyn⟩ := _hr14
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hr
    refine h j' y' { lt := hj', rr := hy', zone := hrz, owner := hyn, sel := Or.inl ?_ }
    obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy'
    rw [hty, DnsResponderStore.fin16_val, hrk]; exact Or.inl rfl
  · rw [hc] at h; exact h

/-- With the switch `WildC` gives, a row of a TYPE the QTYPE selects or a
CNAME at `src` gives a row `wildcard` answers from. -/
theorem atSrc_some {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {z : Usize}
    {qtype : U16} {cn : Bool} {src : Dns.Name}
    (hcn : cn = true ↔ ¬ DnsResponderLookupExact.BesideAt (recordRows MI s) (octetsOf MI s) z qtype src)
    (h : ∃ j y, AtSrc MI s z qtype true src j y) : ∃ j y, AtSrc MI s z qtype cn src j y := by
  obtain ⟨j, y, hy⟩ := h
  exact Classical.byContradiction fun hno => noAtSrc_true hcn (fun j y h => hno ⟨j, y, h⟩) j y hy

theorem wildC_err (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (any : responder.write.AnyAnswer)
    (src m : Dns.Name) (A0 : List Dns.RR)
    (aa0 : Bool) (e : responder.resolve.Full) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    WildC MI config held s z qtype any src m A0 aa0 (.Err e) s' rp' := by
  classical
  obtain ⟨wanted, answered⟩ := DnsResponderLookupExact.AnsweredSpec.exists MI s qtype any z src
  exact ⟨wanted, decide (¬ DnsResponderLookupExact.BesideAt (recordRows MI s) (octetsOf MI s) z wanted src), answered,
    decide_eq_true_iff, ⟨nofun, nofun⟩⟩

/-- What `nxdomain` gives when it completes the answer (the conclusion of
`nxdomain_spec`): the answer section `A` kept, NXDOMAIN, AA kept; it never
goes on to another name. -/
def NxOut (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (A : List Dns.RR) (aa0 : Bool) (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (r = .Ok .Done → AInv MI config held .Authority A s' rp' ∧ rp'.rcode = responder.write.NXDOMAIN ∧
    rp'.aa = aa0) ∧ (∀ a l, r ≠ .Ok (.Next a l))

theorem wildOut_err (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (z : Usize) (qtype wanted : U16) (cname : Bool) (src m : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool)
    (e : responder.resolve.Full) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    WildOut MI config held z qtype wanted cname src m A0 aa0 (.Err e) s' rp' :=
  ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

theorem nxOut_err (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (A : List Dns.RR) (aa0 : Bool) (e : responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    NxOut MI config held A aa0 (.Err e) s' rp' :=
  ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

/-- Some row of zone `z` is owned by the name `n` or a name below it: what
`name_exists` tests. -/
def Occupied (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (n : Dns.Name) : Prop :=
  ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y, DnsResponderLookupNegative.RowBelow (recordRows MI s) (octetsOf MI s) z.val n j hj y

/-- `name_exists` is true exactly when the name is `Occupied`. -/
theorem name_exists_occ (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : DnsResponderStore.StoreGoodW MI w config s) (z : Usize) (x : Slice U8) (a : Usize)
    (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) {b : Bool}
    (hb : responder.store.Server.name_exists MI s z x a = ok b) : b = true ↔ Occupied MI s z n := by
  obtain ⟨b', hb', hiff⟩ := name_exists_spec MI hlaw hg z x a n rest hv hx
  rw [hb, ok.injEq] at hb'; subst hb'
  constructor
  · intro ht
    by_contra hno
    have := hiff.mpr (fun j hj y hy hz hab => hno ⟨j, hj, y, { rr := hy, zone := (by rw [hz]), below := hab }⟩)
    rw [ht] at this; cases this
  · rintro ⟨j, hj, y, hyzb⟩
    have hy := hyzb.rr; have hz := UScalar.eq_of_val_eq hyzb.zone; have hab := hyzb.below
    cases b
    · exact absurd hab (hiff.mp rfl j hj y hy hz)
    · rfl

/-! ## Staging keeps the rows -/

/-- A step that rewrites only the stage, keeps its staged octets and stages
no fewer keeps the RRs the rows stand for. -/
theorem built_staged {MI : responder.Memory M Z R B O S X}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {L : Secs} (hb : Built MI s rp L)
    {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    Built MI s' rp' L := by
  obtain ⟨st, rows, hba⟩ := hb
  have hst := hba.stage_ref; have hrows := hba.sections_ref; have hstg := hba.staged_le; have hA := hba.answers_len
  have hN := hba.authorities_len; have hG := hba.glue_len; have hE := hba.extra_len; have hcnt := hba.sections_fit
  have fA := hba.answers_flat; have fN := hba.authorities_flat; have fG := hba.glue_flat; have fE := hba.extra_flat
  obtain ⟨st', hst', hl, htk⟩ := hm.keeps.stage hst
  have hi := hm.staged
  have hp : st.val.take rp.staged.val <+: st'.val.take rp'.staged.val := by
    rw [← htk]
    have : st'.val.take rp.staged.val = (st'.val.take rp'.staged.val).take rp.staged.val := by
      rw [List.take_take, Nat.min_eq_left (by simpa using hi)]
    rw [this]; exact List.take_prefix _ _
  obtain ⟨t, rfl, hc⟩ := hshape
  rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩
  · exact ⟨st', rows, {
      stage_ref := hst', sections_ref := hrows, staged_le := by rw [hl]; exact hle st hst,
      answers_len := hA, authorities_len := hN, glue_len := hG, extra_len := hE, sections_fit := hcnt,
      answers_flat := forall₂_prefix hp fA, authorities_flat := forall₂_prefix hp fN,
      glue_flat := forall₂_prefix hp fG, extra_flat := forall₂_prefix hp fE }⟩
  · exact ⟨st', rows, {
      stage_ref := hst', sections_ref := hrows, staged_le := by rw [hl]; exact hle st hst,
      answers_len := hA, authorities_len := hN, glue_len := hG, extra_len := hE, sections_fit := hcnt,
      answers_flat := forall₂_prefix hp fA, authorities_flat := forall₂_prefix hp fN,
      glue_flat := forall₂_prefix hp fG, extra_flat := forall₂_prefix hp fE }⟩

theorem ainv_staged {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    AInv MI config held ph A s' rp' := by
  have hAI11 := hI; have hg := hAI11.good; have hd := hAI11.data; obtain ⟨L, hR202⟩ := hAI11.rows; have hb := hR202.built; have hf := hR202.allFrom; have ho := hR202.isOpen; have ha := hR202.an
  obtain ⟨hg', hd'⟩ := keeps_good MI hm.keeps hg
  exact {
    good := hg',
    data := (by rw [hd', hd]),
    rows := ⟨L, { built := built_staged hb hshape hm hle, allFrom := hf, isOpen := ho, an := ha }⟩ }

/-! ## Names in the stage -/

theorem take_drop_of_take {α : Type} {x y : List α} {p a l : Nat} (h : x.take p = y.take p)
    (hal : a + l ≤ p) : (x.drop a).take l = (y.drop a).take l := by
  have e : x.take (a + l) = y.take (a + l) := by
    have h1 : (x.take p).take (a + l) = (y.take p).take (a + l) := by rw [h]
    simpa [List.take_take, Nat.min_eq_left hal] using h1
  have e2 := congrArg (List.drop a) e
  simpa [List.drop_take] using e2


theorem valid_drop {m : Dns.Name} (hv : m.Valid) (k : Nat) : Dns.Name.Valid (m.drop k) := by
  refine ⟨fun l hl => hv.1 l (List.mem_of_mem_drop hl), ?_⟩
  rw [← Dns.Wire.length_flat]
  have h1 := congrArg List.length (flat_split m k)
  have h2 : m.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
  simp only [List.length_append] at h1
  omega

/-- The wildcard name below `m.drop k`, for `0 < k`, is a valid name no
longer than `m`. -/
theorem valid_star {m : Dns.Name} (hv : m.Valid) {k : Nat} (hk0 : 0 < k) (hkl : k ≤ m.length) :
    Dns.Name.Valid (Dns.wildcardLabel :: m.drop k) ∧
      (Dns.Name.flat (Dns.wildcardLabel :: m.drop k)).length = 2 + (Dns.Name.flat (m.drop k)).length := by
  have hfl : (Dns.Name.flat (Dns.wildcardLabel :: m.drop k)).length = 2 + (Dns.Name.flat (m.drop k)).length := by
    rw [name_flat_cons']; simp [Dns.wildcardLabel]; omega
  refine ⟨⟨fun l hl => ?_, ?_⟩, hfl⟩
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨by simp [Dns.wildcardLabel], by simp [Dns.wildcardLabel]⟩
    · exact hv.1 l (List.mem_of_mem_drop hl)
  · rw [← Dns.Wire.length_flat, hfl]
    have h2 : m.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hv.2
    obtain ⟨l0, m', rfl⟩ : ∃ l0 m', m = l0 :: m' := by
      cases m with
      | nil => simp at hkl; omega
      | cons l0 m' => exact ⟨l0, m', rfl⟩
    have hl0 : 1 ≤ l0.length := (hv.1 l0 (List.mem_cons_self ..)).1
    have hd : (l0 :: m').drop k = m'.drop (k - 1) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp
    rw [hd]
    rw [hd] at hfl
    have h3 := congrArg List.length (flat_split m' (k - 1))
    rw [name_flat_cons'] at h2
    simp only [List.length_cons, List.length_append] at h2 h3
    omega

/-- `name_end` of a name in line: the octet after its root. -/
theorem name_end_flat (x : Slice U8) (n : Dns.Name) :
    ∀ (here e : Usize), (∀ l ∈ n, Dns.Label.Valid l) →
      Dns.Wire.At (wireOf x.val) here.val n.flat → zones.name_end x here = ok e →
      e.val = here.val + n.flat.length := by
  induction n with
  | nil =>
    intro here e _ ⟨post, hpost⟩ h
    have hl : here.val < x.length := by
      have := congrArg List.length hpost
      simp [Dns.Name.flat, wireOf] at this; simp only [Slice.length]; omega
    have hz : x.val[here.val]'hl = 0#u8 := by
      rw [DnsResponderStore.wire_drop_cons x.val here.val hl] at hpost
      simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append,
        List.cons_append, List.cons.injEq] at hpost
      have := congrArg UInt8.toNat hpost.1
      simp at this; scalar_tac
    cases (DnsEffect.Zones.name_end_effect x here e).mp h with
    | past out => simp only [Slice.length] at hl out; omega
    | root zero after => simp [Dns.Name.flat]; omega
    | label read nonzero skip rest =>
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at read
      exact absurd (read ▸ hz) nonzero
  | cons l ls ih =>
    intro here e hv ⟨post, hpost⟩ h
    have hlv := hv l (List.mem_cons_self ..)
    rw [DnsResponderStore.flat_cons] at hpost ⊢
    have hl : here.val < x.length := by
      have := congrArg List.length hpost
      simp [wireOf] at this; simp only [Slice.length]; omega
    rw [DnsResponderStore.wire_drop_cons x.val here.val hl] at hpost
    simp only [List.cons_append, List.cons.injEq] at hpost
    obtain ⟨htag, hrest⟩ := hpost
    have htv : (x.val[here.val]'hl).val = l.length := by
      have := congrArg UInt8.toNat htag
      simp at this
      have h64 : l.length < 256 := by have := hlv.2; omega
      rw [Nat.mod_eq_of_lt h64] at this; scalar_tac
    have hnz : x.val[here.val]'hl ≠ 0#u8 := by
      intro h; rw [h] at htv; have h1 := hlv.1; have h0 : (0#u8 : U8).val = 0 := rfl; omega
    cases (DnsEffect.Zones.name_end_effect x here e).mp h with
    | past out => simp only [Slice.length] at hl out; omega
    | root zero after =>
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at zero
      exact absurd zero hnz
    | label read nonzero skip rest =>
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at read
      subst read
      obtain ⟨nx, hnx, rest'⟩ : ∃ nx : Usize, nx.val = here.val + 1 + l.length ∧ DnsEffect.Zones.NameEnd x nx e :=
        ⟨_, by omega, rest⟩
      have hat : Dns.Wire.At (wireOf x.val) nx.val (Dns.Name.flat ls) := by
        refine ⟨post, ?_⟩
        rw [hnx, ← List.drop_drop, hrest, List.append_assoc, List.drop_append_of_le_length (by simp)]
        simp
      have := ih nx e (fun l' hl' => hv l' (List.mem_cons_of_mem _ hl')) hat
        ((DnsEffect.Zones.name_end_effect x nx e).mpr rest')
      simp only [List.length_cons, List.length_append]; omega

/-! ## `closest` -/

/-- What staging `*.` and the ancestor `m.drop k` gives `closest` when both
go in: the stage rewritten and the staged octets grown, with the wildcard name
`src` staged where the staged octets ended; the invariant and the name kept. -/
structure StarStaged (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (A : List Dns.RR) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize)
    (m src : Dns.Name) (s2 : responder.Server M Z R B O S X) (rp2 : responder.write.Reply) : Prop where
  stage : ∃ t2, s2 = { s with arenas := { s.arenas with stage := t2 } }
  staged : ∃ i2 : Usize, rp2 = { rp with staged := i2 } ∧ i2.val = rp.staged.val + src.flat.length
  star : ∀ st2, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok st2 →
    Dns.Wire.At (wireOf (st2.val.take rp2.staged.val)) rp.staged.val src.flat
  inv : AInv MI config held .Answer A s2 rp2
  named : NameIs MI s2 rp2 at_ len m
  moves : Moves MI rp.staged.val s rp s2 rp2

/-- The ancestor `m.drop k` of the staged name `m` lies in the staged octets, as part of `m`. -/
theorem ancestor_inside (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {at_ len ancestor : Usize} {m : Dns.Name} {k : Nat} (hm : NameIs MI s rp at_ len m) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {rest : Dns.Bytes}
    (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest)
    (hanc : (st.val.drop ancestor.val).map u8b = Dns.Name.flat (m.drop k) ++ rest) :
    ancestor.val + (Dns.Name.flat (m.drop k)).length ≤ rp.staged.val := by
  have hmat := at_len (hm.2.2 st hst) (DnsResponderLookupExact.flat_pos m)
  have hsplit := congrArg List.length (flat_split m k)
  have hl1 := congrArg List.length hrest
  have hl2 := congrArg List.length hanc
  have hdp := DnsResponderLookupExact.flat_pos (m.drop k)
  simp only [List.length_map, List.length_drop, List.length_append, wireOf_length, List.length_take] at hmat hsplit hl1 hl2
  omega

/-- `Server::closest` stages `*.` before the ancestor `m.drop k` of the name
`m` (in place, at `ancestor`): the spec's wildcard source `*.<m.drop k>`
(RFC 4592 2.2.1). -/
theorem closest_staged (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (k : Nat) (hk0 : 0 < k)
    (hkl : k ≤ m.length) (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (rest : Dns.Bytes) (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (ancestor : Usize)
    (hanc : (st.val.drop ancestor.val).map u8b = Dns.Name.flat (m.drop k) ++ rest)
    {s2 : responder.Server M Z R B O S X} {rp2 : responder.write.Reply}
    (hsg : DnsEffect.Responder.Resolve.Closest.Staged MI s rp ancestor true s2 rp2) :
    StarStaged MI config held A s rp at_ len m (Dns.wildcardLabel :: m.drop k) s2 rp2 := by
  set src : Dns.Name := Dns.wildcardLabel :: m.drop k with hsrc
  obtain ⟨hsv, hsfl⟩ := valid_star hm.1 hk0 hkl
  -- lengths
  have hstg : rp.staged.val ≤ st.length := by
    obtain ⟨L, hR405⟩ := hI.rows; obtain ⟨st0, rows, hba⟩ := hR405.built
    have hst' := hba.stage_ref; have hstg := hba.staged_le
    rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
  have hanc_v := ancestor_inside MI hm hst hrest hanc
  have hslen : st.length = st.val.length := rfl
  have hmax : st.length ≤ Usize.max := slice_len_le st
  have hxv : DnsEffect.Responder.Resolve.starLabel.val = [1#u8, 42#u8] := by
    simp [DnsEffect.Responder.Resolve.starLabel, Array.to_slice, Array.make]
  cases hsg with
  | @staged st0 e rst a1 a2 s1 s2 rp1 rp2 hst0 hiend hrstv h1 h2 =>
    rw [hst, ok.injEq] at hst0; subst hst0
    have hev := name_end_flat st (m.drop k) ancestor e (valid_drop hm.1 k).1
      ⟨rest, by have := hanc; rw [List.map_drop] at this; exact this⟩ hiend
    have hrl : rst.val = (Dns.Name.flat (m.drop k)).length := by omega
    obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
    obtain ⟨hm1, -, -⟩ := stage_len_moves MI hlaw s rp _ _ _ rp.staged.val le_rfl Ls hLs h1
    have hsh1 := stage_shape MI hlaw s rp _ _ _ h1
    obtain ⟨t1, st1, hs1, _hr10⟩ := stage_prefix MI hlaw s rp _ _ _ st hst hstg h1
    obtain ⟨hst1, hl1', hc1⟩ := _hr10
    rcases hc1 with ⟨hnone, -, -⟩ | ⟨-, -, hroom1, hi1⟩
    · cases hnone
    obtain ⟨i1, hi1v, hrp1, hP1⟩ := hi1
    subst hs1 hrp1
    have hi1v' : i1.val = rp.staged.val + 2 := by simpa using hi1v
    have hroom1' : rp.staged.val + 2 ≤ st.length := by simpa using hroom1
    have I1 := ainv_staged hI hsh1 hm1 (fun st' h' => by
      rw [hst, ok.injEq] at h'; subst h'; show i1.val ≤ _; rw [hi1v']; exact hroom1')
    have hL1 := hm1.keeps.stageLen hLs hlaw
    obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw _ _ _ _ _ le_rfl Ls hL1 h2
    have hsh2 := stage_again_shape MI hlaw _ _ _ _ h2
    obtain ⟨t2, st2, i2, hsap⟩ :=
      stage_again_prefix MI hlaw _ _ ancestor rst st1 hst1 h2
    have hs2 := hsap.server_eq; have hst2 := hsap.stage_ref; have hl2' := hsap.len_eq; have ha2 := hsap.at_eq
    have hrp2 := hsap.reply_eq; have hi2v := hsap.staged_val; have hfit2 := hsap.src_le; have hi2le := hsap.dst_le
    have hP2 := hsap.prefix_eq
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
    exact {
      stage := ⟨t2, rfl⟩
      staged := ⟨i2, rfl, by rw [hi2v, hsfl, hrl]; show i1.val + _ = _; omega⟩
      star := fun st' h' => by rw [hst2, ok.injEq] at h'; subst h'; exact hstar
      inv := I2
      named := hm2n
      moves := hm12 }

/-- The stage refuses `*.` and the ancestor `m.drop k` only when it has no room for them. -/
theorem closest_full (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {st : Slice U8} {ancestor : Usize} {m : Dns.Name} {k : Nat}
    (valid : m.Valid) (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (inside : ancestor.val + (Dns.Name.flat (m.drop k)).length ≤ rp.staged.val)
    (there : Dns.Wire.At (wireOf st.val) ancestor.val (Dns.Name.flat (m.drop k)))
    (staged : DnsEffect.Responder.Resolve.Closest.Staged MI s rp ancestor false s' rp') :
    st.length < rp.staged.val + 2 + (Dns.Name.flat (m.drop k)).length := by
  have stage : StageLen MI s st.length := fun st' view' => congrArg _ (DnsEffect.Lib.ok_inj (view'.symm.trans view))
  cases staged with
  | starFull _ _ _ star =>
    have := stage_refused MI hlaw stage (by simp [DnsEffect.Responder.Resolve.starLabel, Array.to_slice, Array.make]) star
    scalar_tac
  | ancestorFull view' nameEnd rest_ star again =>
    obtain rfl := DnsEffect.Lib.ok_inj (view.symm.trans view')
    have := name_end_flat st (m.drop k) ancestor _ (valid_drop valid k).1 there nameEnd
    obtain ⟨moves, grown, -⟩ := stage_len_moves MI hlaw s rp _ _ _ _ le_rfl _ stage star
    obtain ⟨rfl, grown, -⟩ := grown _ rfl
    have := stage_again_refused MI hlaw (moves.keeps.stageLen stage hlaw) (by scalar_tac) again
    scalar_tac

/-! ## `absent` -/

/-- `m.drop k` is the closest encloser of `m`: the first of its ancestors that zone `z` holds (RFC 4592 2.2.1). -/
structure Encloser (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize) (m : Dns.Name) (k : Nat) : Prop where
  pos : 0 < k
  le : k ≤ m.length
  held : Occupied MI s z (m.drop k)
  first : ∀ j, 0 < j → j < k → ¬ Occupied MI s z (m.drop j)

theorem Encloser.unique {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {z : Usize} {m : Dns.Name} {j k : Nat}
    (a : Encloser MI s z m j) (b : Encloser MI s z m k) : j = k := by
  rcases Nat.lt_trichotomy j k with before | same | after
  · exact absurd a.held (b.first j a.pos before)
  · exact same
  · exact absurd b.held (a.first k b.pos after)

/-- What `absent` runs for the name `m`: `wildcard`, with the wildcard below the closest encloser on the stage, or `nxdomain` when the zone holds
no such wildcard. It stops before that when the stage has no room for the wildcard's name. -/
inductive Finds (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR) (A : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize) (m : Dns.Name) (ask : responder.Ask) :
    core.result.Result responder.resolve.Step responder.resolve.Full → responder.Server M Z R B O S X → responder.write.Reply → Prop
  | star {k : Nat} {s2 s' : responder.Server M Z R B O S X} {rp2 rp' : responder.write.Reply} {r} (encloser : Encloser MI s z m k)
      (isHeld : Occupied MI s z (Dns.wildcardLabel :: m.drop k))
      (staged : StarStaged MI config held A s rp at_ len m (Dns.wildcardLabel :: m.drop k) s2 rp2)
      (run : responder.resolve.Server.wildcard MI s2 rp2 z at_ len rp.staged = ok (r, s', rp')) : Finds MI config held A s rp z at_ len m ask r s' rp'
  | full {k : Nat} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {st : Slice U8} (encloser : Encloser MI s z m k)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (short : st.length < rp.staged.val + 2 + (Dns.Name.flat (m.drop k)).length) : Finds MI config held A s rp z at_ len m ask (.Err ()) s' rp'
  | none {s2 s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {r}
      (noStar : (∀ k, 0 < k → k ≤ m.length → ¬ Occupied MI s z (m.drop k)) ∨
        ∃ k, Encloser MI s z m k ∧ ¬ Occupied MI s z (Dns.wildcardLabel :: m.drop k))
      (keeps : Keeps MI rp.staged.val s s2) (inv : AInv MI config held .Answer A s2 rp)
      (run : responder.resolve.Server.nxdomain MI s2 rp z at_ len ask = ok (r, s', rp')) :
      Finds MI config held A s rp z at_ len m ask r s' rp'

/-- `Server::closest` at the closest encloser, which lies in the name `m` at `ancestor`. -/
theorem closest_finds (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp) {z : Usize}
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) {k : Nat} (encloser : Encloser MI s z m k)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (rest : Dns.Bytes) (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (ancestor : Usize)
    (hanc : (st.val.drop ancestor.val).map u8b = Dns.Name.flat (m.drop k) ++ rest) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z (at_, len) ancestor ask = ok (r, s', rp')) :
    Finds MI config held A s rp z at_ len m ask r s' rp' := by
  obtain ⟨hsv, -⟩ := valid_star hm.1 encloser.pos encloser.le
  have hstg : rp.staged.val ≤ st.length := by
    obtain ⟨L, hR406⟩ := hI.rows; obtain ⟨st0, rows, hba⟩ := hR406.built
    have hst' := hba.stage_ref; have hstg := hba.staged_le
    rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
  rcases (DnsEffect.Responder.Resolve.closest_effect MI s rp z at_ len ancestor ask r s' rp').mp h with
    ⟨hsg⟩ | ⟨hsg, hst2, hb2, h⟩ | ⟨hsg, hst2, hb2, h⟩
  · exact .full encloser hst (closest_full MI hlaw hm.1 hst (ancestor_inside MI hm hst hrest hanc)
    ⟨rest, by have := hanc; rw [List.map_drop] at this; exact this⟩ hsg)
  · have hS := closest_staged MI hlaw hI at_ len m hm k encloser.pos encloser.le st hst rest hrest ancestor hanc hsg
    obtain ⟨t2, rfl⟩ := hS.stage
    obtain ⟨restS, hrestS⟩ := drop_of_at (hS.star _ hst2)
    exact .star encloser ((name_exists_occ MI hlaw (hS.inv.good.toW MI none) z _ rp.staged _ restS hsv hrestS hb2).mp rfl) hS h
  · have hS := closest_staged MI hlaw hI at_ len m hm k encloser.pos encloser.le st hst rest hrest ancestor hanc hsg
    obtain ⟨t2, rfl⟩ := hS.stage
    obtain ⟨i2, rfl, -⟩ := hS.staged
    obtain ⟨restS, hrestS⟩ := drop_of_at (hS.star _ hst2)
    have hocc := name_exists_occ MI hlaw (hS.inv.good.toW MI none) z _ rp.staged _ restS hsv hrestS hb2
    refine .none (.inr ⟨k, encloser, fun ho => nomatch hocc.mpr ho⟩) hS.moves.keeps (ainv_staged hI ⟨t2, rfl, Or.inl ⟨rfl, rfl⟩⟩ {
      keeps := hS.moves.keeps,
      staged := le_rfl,
      qname_len := rfl,
      echo := rfl,
      qtype := rfl,
      qclass := rfl,
      opt := rfl,
      any := rfl,
      room := hS.moves.keeps.room (le_refl _) } (fun st' h' => by rw [hst, ok.injEq] at h'; subst h'; exact hstg)) h

/-- `absent`'s walk over the ancestors `m.drop j`, `m.drop (j+1)`, ... of
the name `m`: it stops at the closest encloser. -/
theorem absent_walk_finds (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (st : Slice U8) (labels : Usize) (m : Dns.Name) (rest : Dns.Bytes)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (hlab : labels.val = m.length)
    (rp : responder.write.Reply) (j : Usize) {r s' rp'} (hj1 : 1 ≤ j.val)
    (hI : AInv MI config held .Answer A s rp) (hm : NameIs MI s rp at_ len m)
    (hprev : ∀ k, 0 < k → k < j.val → ¬ Occupied MI s z (m.drop k))
    (w : DnsEffect.Responder.Resolve.Absent.Walk MI s rp z at_ len ask st labels j r s' rp') :
    Finds MI config held A s rp z at_ len m ask r s' rp' := by
  induction w with
  | @up j j1 anc res s'' rp'' hjl hskip hnot hstep _ ih =>
    obtain ⟨pos, hpos, hposd⟩ := skip_spec st at_ j m rest (by omega) hm.1.1 hrest
    rw [hpos, ok.injEq] at hskip; subst hskip
    have hocc := name_exists_occ MI hlaw (hI.good.toW MI none) z st pos (m.drop j.val) rest
      (valid_drop hm.1 _) hposd hnot
    refine ih (by omega) (fun k hk0 hkj => ?_)
    rcases Nat.lt_or_ge k j.val with hk | hk
    · exact hprev k hk0 hk
    · have hkj' : k = j.val := by omega
      subst hkj'
      exact fun ho => by have := hocc.mpr ho; cases this
  | @closest j anc res s'' rp'' hjl hskip hheld hfound =>
    obtain ⟨pos, hpos, hposd⟩ := skip_spec st at_ j m rest (by omega) hm.1.1 hrest
    rw [hpos, ok.injEq] at hskip; subst hskip
    have hocc := name_exists_occ MI hlaw (hI.good.toW MI none) z st pos (m.drop j.val) rest
      (valid_drop hm.1 _) hposd hheld
    exact closest_finds MI hlaw hI at_ len m hm ⟨by omega, by omega, hocc.mp rfl, hprev⟩ st hst rest hrest pos hposd ask hfound
  | @none j res s'' rp'' hpast hnx =>
    exact .none (.inl fun k hk0 hkl => hprev k hk0 (by omega)) (Keeps.refl MI _ s) hI hnx

theorem absent_finds (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp) (z : Usize)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    Finds MI config held A s rp z at_ len m ask r s' rp' := by
  rcases (DnsEffect.Responder.Resolve.absent_effect MI s rp z at_ len ask r s' rp').mp h with
    ⟨hst, hlab, w⟩
  obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 _ hst)
  obtain ⟨lv, hlv, hlvv⟩ := DnsEngineNames.zones_labels_rfc _ at_ m rest hm.1 hrest
  rw [hlv, ok.injEq] at hlab; subst hlab
  exact absent_walk_finds MI hlaw s z at_ len ask _ lv m rest hst hrest hlvv rp 1#usize
    (by simp) hI hm (fun k hk0 hk1 => absurd hk1 (by simp; omega)) w

/-- What `absent` gives for the name `m` of zone `z`: the first ancestor
`m.drop k` the zone holds, and the wildcard below it (`WildOut`) or NXDOMAIN
(`NxOut`) as the zone holds it or not; or no such ancestor, and NXDOMAIN. -/
def AbsentOut (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (any : responder.write.AnyAnswer)
    (m : Dns.Name) (A : List Dns.RR)
    (aa0 : Bool) (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (∃ k, Encloser MI s z m k ∧
    (Occupied MI s z (Dns.wildcardLabel :: m.drop k) →
      WildC MI config held s z qtype any (Dns.wildcardLabel :: m.drop k) m A aa0 r s' rp') ∧
    (¬ Occupied MI s z (Dns.wildcardLabel :: m.drop k) → NxOut MI config held A aa0 r s' rp')) ∨
  ((∀ k, 0 < k → k ≤ m.length → ¬ Occupied MI s z (m.drop k)) ∧ NxOut MI config held A aa0 r s' rp')

/-- `absent` on the name `m` staged at `at_`. -/
theorem absent_spec (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (hrc : rp.rcode = responder.write.NOERROR) (z : Usize) (hz : z.val < s.zones_len.val)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    AbsentOut MI config held s z rp.qtype rp.any m A rp.aa r s' rp' := by
  cases absent_finds MI hlaw hI z at_ len m hm ask h with
  | full encloser => exact .inl ⟨_, encloser, fun _ => wildC_err .., fun _ => nxOut_err ..⟩
  | none noStar keeps inv nx =>
    have hnx := nxdomain_spec MI hlaw inv z at_ len (by rwa [Keeps.zones_len keeps]) ask nx
    rcases noStar with none_ | ⟨k, encloser, no⟩
    · exact .inr ⟨none_, hnx⟩
    · exact .inl ⟨k, encloser, fun ho => absurd ho no, fun _ => hnx⟩
  | @star k _ _ _ _ _ encloser hocc hS h =>
    refine .inl ⟨k, encloser, fun _ => ?_, fun hn => absurd hocc hn⟩
    obtain ⟨hsv, -⟩ := valid_star hm.1 encloser.pos encloser.le
    set src : Dns.Name := Dns.wildcardLabel :: m.drop k
    obtain ⟨t2, rfl⟩ := hS.stage
    obtain ⟨i2, rfl, -⟩ := hS.staged
    obtain ⟨L, hR5⟩ := hS.inv.rows; have hbL := hR5.built; have haL := hR5.an
    match (DnsEffect.Responder.Resolve.wildcard_effect MI _ _ z at_ len rp.staged r s' rp').mp h with
    | .mk (w := w) (b := bb) (answered := hans) (beside := hbb) (walk := hwalk) .. =>
      have hspec := DnsResponderLookupExact.answered_type_spec MI hlaw hS.inv.good z rp.staged src hsv hS.star hans
      obtain ⟨bb', hbb', hbiff⟩ := DnsResponderLookupExact.beside_answers_spec MI hlaw hS.inv.good z rp.staged w src
        (rp := { rp with staged := i2 }) hsv hS.star
      rw [hbb', ok.injEq] at hbb; subst hbb
      refine ⟨w, decide (¬ bb' = true), hspec, ⟨fun h1 hB => ?_, fun h1 => ?_⟩, ?_⟩
      · rw [hbiff.mpr hB] at h1; simp at h1
      · simp only [decide_eq_true_eq]; exact fun hbb => h1 (hbiff.mp hbb)
      exact wildcard_walk_spec MI hlaw z at_ len rp.staged rp.qtype w (decide (¬ bb' = true)) m src A rp.aa _ _ none
        0#i32 0#usize r s' rp' L hS.inv.toInv hbL hz hrc rfl hS.named hS.star hsv ⟨[], by rw [haL]; simp, by simp⟩
        (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun _ j hj => absurd hj (Nat.not_lt_zero _))
        (by simp) (fun a l h => by cases h) (fun _ _ _ j hj => absurd hj (Nat.not_lt_zero _)) hwalk

/-! ## Against the zone's names -/

theorem occupied_iff (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) (n : Dns.Name) :
    Occupied MI s z n ↔
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 n := by
  exact (nameExists_iff MI hg z.val hzl n).symm

/-- The wildcard below the closest ancestor that the zone holds covers the name. -/
theorem Encloser.covers {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
    (good : DnsResponderStore.StoreGood MI config s) {z : Usize} {inUse : z.val < (zoneRows MI s).length} {m : Dns.Name} {k : Nat}
    (encloser : Encloser MI s z m k) (isHeld : Occupied MI s z (Dns.wildcardLabel :: m.drop k))
    (here : (zoneOf MI s z.val (zoneRows MI s)[z.val]).1.Contains m)
    (absent : ¬ (zoneOf MI s z.val (zoneRows MI s)[z.val]).1.NameExists (zoneOf MI s z.val (zoneRows MI s)[z.val]).2.1
      (zoneOf MI s z.val (zoneRows MI s)[z.val]).2.2 m) :
    Dns.WildcardSource (zoneOf MI s z.val (zoneRows MI s)[z.val]).1 (zoneOf MI s z.val (zoneRows MI s)[z.val]).2.1
      (zoneOf MI s z.val (zoneRows MI s)[z.val]).2.2 m (Dns.wildcardLabel :: m.drop k) :=
  have held := occupied_iff MI good z inUse
  ⟨here, absent, k, encloser.pos, encloser.le, (held _).mp encloser.held, fun j pos lt is => encloser.first j pos lt ((held _).mpr is), rfl,
    (held _).mp isHeld⟩

/-- A name with no ancestor in the zone, or with no wildcard below the closest one, is below no wildcard. -/
theorem not_covered {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
    (good : DnsResponderStore.StoreGood MI config s) {z : Usize} {inUse : z.val < (zoneRows MI s).length} {m : Dns.Name}
    (none_ : (∀ k, 0 < k → k ≤ m.length → ¬ Occupied MI s z (m.drop k)) ∨
      ∃ k, Encloser MI s z m k ∧ ¬ Occupied MI s z (Dns.wildcardLabel :: m.drop k)) :
    ¬ ∃ star, Dns.WildcardSource (zoneOf MI s z.val (zoneRows MI s)[z.val]).1 (zoneOf MI s z.val (zoneRows MI s)[z.val]).2.1
      (zoneOf MI s z.val (zoneRows MI s)[z.val]).2.2 m star := by
  rintro ⟨_, -, -, j, pos, le, above, first, rfl, isHeld⟩
  have held := occupied_iff MI good z inUse
  rcases none_ with none_ | ⟨k, encloser, noStar⟩
  · exact none_ j pos le ((held _).mpr above)
  · obtain rfl := encloser.unique ⟨pos, le, (held _).mpr above, fun i pos lt is => first i pos lt ((held _).mp is)⟩
    exact noStar ((held _).mpr isHeld)

/-- `AbsentOut` against the zone's names: for a name `m` the zone contains
and does not hold, the wildcard answers from the name's `WildcardSource`
when it has one (RFC 4592 2.2.1, 3.3.1), and otherwise the answer is
NXDOMAIN (RFC 1034 4.3.2 step 3c). -/
theorem absentOut_source (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) {qtype : U16} {any : responder.write.AnyAnswer} {m : Dns.Name}
    {A : List Dns.RR} {aa0 : Bool}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains m)
    (hnx : ¬ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 m)
    (h : AbsentOut MI config held s z qtype any m A aa0 r s' rp') :
    (∃ src, Dns.WildcardSource (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 m src ∧
      WildC MI config held s z qtype any src m A aa0 r s' rp') ∨
    ((¬ ∃ src, Dns.WildcardSource (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 m src) ∧
      NxOut MI config held A aa0 r s' rp') := by
  rcases h with ⟨k, encloser, hw, hn⟩ | ⟨hnone, hnx'⟩
  · by_cases hs : Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · exact .inl ⟨_, encloser.covers hg hs hc hnx, hw hs⟩
    · exact .inr ⟨not_covered hg (.inr ⟨k, encloser, hs⟩), hn hs⟩
  · exact .inr ⟨not_covered hg (.inl hnone), hnx'⟩

/-! ## The SOA of a negative answer (RFC 2308 3) -/

/-- `be32`: the 32-bit number in network order at `at_` (RFC 1035 2.3.2). -/
theorem be32_spec (x : Slice U8) (at_ : Usize) (h : at_.val + 4 ≤ x.val.length) :
    ∃ v : U32, responder.resolve.be32 x at_ = ok v ∧
      v.val = (x.val[at_.val]!).val * 16777216 + (x.val[at_.val + 1]!).val * 65536 +
        (x.val[at_.val + 2]!).val * 256 + (x.val[at_.val + 3]!).val := by
  have hmax : x.val.length ≤ Usize.max := by have := x.property; scalar_tac
  obtain ⟨v, hv, hvv⟩ := DnsEffect.Responder.Resolve.be32_eq x at_ (by omega)
  exact ⟨v, hv, by rw [hvv, DnsEffect.Responder.Resolve.be32Of_in x at_.val h]⟩

/-- Four octets in place that are `beBytes 4 v` stand for `v`. -/
theorem bytes_of_at (l : List U8) (p v : Nat) (hv : v < 2 ^ 32)
    (hat : Dns.Wire.At (wireOf l) p (Dns.beBytes 4 v)) :
    p + 4 ≤ l.length ∧ (l[p]!).val * 16777216 + (l[p + 1]!).val * 65536 + (l[p + 2]!).val * 256 +
      (l[p + 3]!).val = v := by
  have hlen := at_len hat (by rw [Dns.Wire.length_beBytes]; omega)
  rw [Dns.Wire.length_beBytes, wireOf_length] at hlen
  refine ⟨hlen, ?_⟩
  obtain ⟨post, hp⟩ := hat
  have e : (wireOf l).drop p = (l.drop p).map (fun b : U8 => UInt8.ofBitVec b.bv) := by
    simp [wireOf, List.map_drop]
  have hbb : Dns.beBytes 4 v = [(v / 256 / 256 / 256 % 256).toUInt8, (v / 256 / 256 % 256).toUInt8,
      (v / 256 % 256).toUInt8, (v % 256).toUInt8] := by
    simp [Dns.beBytes]
  rw [e, List.drop_eq_getElem_cons (by omega : p < l.length),
    List.drop_eq_getElem_cons (by omega : p + 1 < l.length),
    List.drop_eq_getElem_cons (by omega : p + 1 + 1 < l.length),
    List.drop_eq_getElem_cons (by omega : p + 1 + 1 + 1 < l.length), hbb,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.cons_append, List.cons_append,
    List.cons_append, List.cons_append, List.nil_append] at hp
  have e0 := List.head_eq_of_cons_eq hp
  have p1 := List.tail_eq_of_cons_eq hp
  have e1 := List.head_eq_of_cons_eq p1
  have p2 := List.tail_eq_of_cons_eq p1
  have e2 := List.head_eq_of_cons_eq p2
  have p3 := List.tail_eq_of_cons_eq p2
  have e3 := List.head_eq_of_cons_eq p3
  have t0 := congrArg UInt8.toNat e0
  have t1 := congrArg UInt8.toNat e1
  have t2 := congrArg UInt8.toNat e2
  have t3 := congrArg UInt8.toNat e3
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.reducePow] at t0 t1 t2 t3
  rw [getElem!_pos l p (by omega), getElem!_pos l (p + 1) (by omega), getElem!_pos l (p + 2) (by omega),
    getElem!_pos l (p + 3) (by omega)]
  have g0 : (l[p]'(by omega)).val = (UInt8.ofBitVec (l[p]'(by omega)).bv).toNat := rfl
  have g1 : (l[p + 1]'(by omega)).val = (UInt8.ofBitVec (l[p + 1]'(by omega)).bv).toNat := rfl
  have g2 : (l[p + 2]'(by omega)).val = (UInt8.ofBitVec (l[p + 1 + 1]'(by omega)).bv).toNat := rfl
  have g3 : (l[p + 3]'(by omega)).val = (UInt8.ofBitVec (l[p + 1 + 1 + 1]'(by omega)).bv).toNat := rfl
  rw [g0, g1, g2, g3, t0, t1, t2, t3]
  omega

theorem rdataFormat_soa (c : Nat) : Dns.rdataFormat 6 c = .soa := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa]

/-- A held SOA's RDATA is an SOA's seven fields (RFC 1035 3.3.13). -/
theorem soa_rdata {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow} {row : responder.RecordRow}
    {y : Dns.RR} (hrow : DnsResponderStore.RowOk o lim zs row y) (hlim : lim ≤ o.length)
    (hk : row.kind.val = Dns.RRType.soa) :
    ∃ mn rn ser rf rt ex mi, y.rdata = .soa mn rn ser rf rt ex mi := by
  obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
  have h6 : y.type.val = 6 := by rw [hty, DnsResponderStore.fin16_val, hk]; rfl
  obtain ⟨⟨-, -, hfits, -⟩, -⟩ := DnsResponderStore.rowOk_rrFits hrow hlim
  rw [h6, rdataFormat_soa] at hfits
  cases hr : y.rdata
  case soa mn rn ser rf rt ex mi =>
    refine ⟨mn, rn, ser, ?_⟩
    refine ⟨rf, rt, ex, ?_⟩
    exact ⟨mi, rfl⟩
  case fields f ns tl =>
    rw [hr] at hfits
    obtain ⟨-, hl, -⟩ := hfits
    simp [Dns.Wire.ExtLayout] at hl
  all_goals (rw [hr] at hfits; simp only [Dns.Wire.RData.Fits] at hfits)

/-- The last four octets of an SOA's RDATA are its MINIMUM (RFC 1035
3.3.13). -/
theorem soa_minimum_at {o : Dns.Bytes} {a l : Nat} {mn rn : Dns.Name} {ser rf rt ex mi : Fin (2 ^ 32)}
    (hs : Dns.slice o a l = Dns.flatRData (.soa mn rn ser rf rt ex mi)) (hal : a + l ≤ o.length) :
    4 ≤ l ∧ Dns.Wire.At o (a + l - 4) (Dns.beBytes 4 mi.val) := by
  obtain ⟨P, hP⟩ : ∃ P, Dns.flatRData (.soa mn rn ser rf rt ex mi) = P ++ Dns.beBytes 4 mi.val :=
    ⟨mn.flat ++ rn.flat ++ Dns.beBytes 4 ser.val ++ Dns.beBytes 4 rf.val ++ Dns.beBytes 4 rt.val ++
      Dns.beBytes 4 ex.val, by simp [Dns.flatRData, List.append_assoc]⟩
  rw [hP] at hs
  unfold Dns.slice at hs
  have hl := congrArg List.length hs
  simp only [List.length_take, List.length_drop, List.length_append, Dns.Wire.length_beBytes] at hl
  have hl' : l = P.length + 4 := by omega
  have h1 : o.drop a = P ++ Dns.beBytes 4 mi.val ++ (o.drop a).drop l := by
    rw [← hs]; exact (List.take_append_drop l (o.drop a)).symm
  obtain ⟨R, hR⟩ : ∃ R, o.drop a = P ++ Dns.beBytes 4 mi.val ++ R := ⟨_, h1⟩
  refine ⟨by omega, R, ?_⟩
  have h2 : o.drop (a + l - 4) = (o.drop a).drop P.length := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [h2, hR, List.append_assoc, List.drop_left]

/-- `negative` names its SOA: the zone's SOA row's RR `y` (RDATA the SOA's
fields, MINIMUM `mi`) goes to the end of the authority section with the TTL
`min y.ttl (ttlClamp MINIMUM)` (RFC 2308 3: "the TTL of this record is set
from the minimum of the MINIMUM field of the SOA record and the TTL of the
SOA itself"; RFC 2181 8), the answer section as it is. -/
structure NegativeSoaOut (MI : responder.Memory M Z R B O S X) (A : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z : Usize) (rcode : U16)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Type where
  hzl : z.val < (zoneRows MI s).length
  hsl : ((zoneRows MI s)[z.val]'hzl).soa.val < (recordRows MI s).length
  rr : Dns.RR
  mname : Dns.Name
  rname : Dns.Name
  serial : Fin (2 ^ 32)
  refresh : Fin (2 ^ 32)
  retry : Fin (2 ^ 32)
  expire : Fin (2 ^ 32)
  minimum : Fin (2 ^ 32)
  before : Secs
  after : Secs
  sent : Dns.RR
  rr_eq : rrOf (octetsOf MI s) ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hsl) = some rr
  zone_eq : ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hsl).zone = z
  type_soa : rr.type.val = Dns.RRType.soa
  rdata_soa : rr.rdata = .soa mname rname serial refresh retry expire minimum
  built_before : Built MI s rp before
  an_before : before.an = A
  built_after : Built MI s' rp' after
  an_after : after.an = A
  ns_after : after.ns = before.ns ++ [sent]
  sent_eq : sent = { rr with ttlRaw := sent.ttlRaw }
  sent_ttl : sent.ttlRaw.val = min rr.ttl (Dns.ttlClamp minimum.val)
  rcode_eq : rp'.rcode = rcode
  aa_eq : rp'.aa = rp.aa

theorem negative_soa (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (hph : rank ph ≤ rank .Authority) (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (.Ok (), s', rp')) :
    Nonempty (NegativeSoaOut MI A s rp z rcode s' rp') := by
  have hAI4 := hI; have hg := hAI4.good; have hd := hAI4.data; obtain ⟨L, hR203⟩ := hAI4.rows; have hb := hR203.built; have hf := hR203.allFrom; have ho := hR203.isOpen; have ha := hR203.an
  have ho' : L.Open .Authority := open_mono ho hph
  obtain ⟨hg0, he0⟩ := ho'
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, _hs⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hrs := _hs.row_eq; have hrz := _hs.zone_eq; have hrk := _hs.kind_soa
  have hsoa : ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val < s.records_len.val := by
    have := (List.getElem?_eq_some_iff.mp hrs).1
    rw [DnsResponderStore.recordRows_length MI (hg.toW MI none)] at this; exact this
  obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) _ hsoa
  have hrs' : (recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil = rs :=
    Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hrs)
  have hlim := hg.sizes.octets
  obtain ⟨mn, rn, ser, _hr2⟩ := soa_rdata hrow hlim (by rw [hrs']; exact hrk)
  obtain ⟨rf, rt, ex, _hr3⟩ := _hr2; obtain ⟨mi, hyr⟩ := _hr3
  have hty : y.type.val = Dns.RRType.soa := by
    obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
    rw [hty, DnsResponderStore.fin16_val, hrs']; exact hrk
  obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
  have hflat := hrow.flat
  rw [hyr] at hflat
  have hdl := hrow.data
  obtain ⟨h4, hat⟩ := soa_minimum_at hflat (by omega)
  rw [hov] at hat
  have hocl : (wireOf oc.val).length = oc.val.length := wireOf_length _
  cases (DnsEffect.Responder.Resolve.negative_effect MI s rp z rcode (.Ok ()) s' rp').mp h with
  | @added zr row mnv d n s1 s2 rp1 r2 b soa h1 hfits hlast hr2 hp =>
    cases soa with
    | mk hzr' hrow' hoc' hfit0 hi1v hmnv =>
      rw [hzr, ok.injEq] at hzr'; subst hzr'
      rw [hrec, ok.injEq] at hrow'; subst hrow'
      rw [hoc, ok.injEq] at hoc'; subst hoc'
      obtain ⟨i1, hi1v, hmnv⟩ : ∃ i1 : Usize, i1.val + 4 =
          ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).data.val +
            ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).data_len.val ∧
          responder.resolve.be32 oc i1 = ok mnv := ⟨_, hi1v, hmnv⟩
      have hi1v' : i1.val = ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).data.val +
          ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).data_len.val - 4 := by
        omega
      rw [← hi1v'] at hat
      obtain ⟨hfit, hval⟩ := bytes_of_at oc.val i1.val mi.val mi.isLt hat
      obtain ⟨mn', hmn', hmnvv⟩ := be32_spec oc i1 hfit
      rw [hmnv, ok.injEq] at hmn'; subst hmn'
      have hmin : mnv.val = mi.val := by rw [hmnvv]; exact hval
      have hrt := hrow.ttl
      have hyttl : y.ttl = ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).ttl.val := by
        obtain ⟨-, -, htl⟩ := DnsResponderStore.rrOf_fields hrow.rr
        unfold Dns.RR.ttl
        rw [htl]
        have hv : (fin32 ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).ttl).val =
            ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).ttl.val := rfl
        simp only [hv, hrt, ↓reduceIte]
      have httlv : (DnsEffect.Responder.Resolve.soaTtl
          ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).ttl mnv).val =
          min y.ttl (Dns.ttlClamp mi.val) := by
        rw [DnsEffect.Responder.Resolve.soaTtl_val, hyttl, ← hmin]
        unfold Dns.ttlClamp
        rw [show (2 : Nat) ^ 31 = 2147483648 by norm_num]
      have hb' : Built MI s { rp with rcode := rcode } L := hb.withHead rfl rfl rfl rfl rfl rfl
      have hAB9 := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
        ⟨hg0, he0⟩ (fun a l h => by cases h) h1
      have e1 := hAB9.rcode; have e2 := hAB9.aa; have e3 := hAB9.blocked; have hadd := hAB9.on_ok
      obtain ⟨hil', y', hAA10⟩ := hadd _ rfl; have hy' := hAA10.rr; have hb1 := hAA10.built
      have hyy : y' = y := by
        rw [hrow.rr] at hy'; exact (Option.some.inj hy').symm
      subst hyy
      have hbN : Built MI s1 rp' { L with ns := L.ns ++ [{ y' with «name» := y'.name }] } := by
        have := hb1; simp only [Secs.add] at this; exact this
      have hb2 := built_ttl MI hlaw hbN hg0 he0 n (by omega) _ hr2 hp
      refine ⟨{
        hzl := hzl, hsl := hil, rr := y', mname := mn, rname := rn,
        serial := ser, refresh := rf, retry := rt, expire := ex, minimum := mi,
        before := L, after := _, sent := _,
        rr_eq := hrow.rr, zone_eq := ?_, type_soa := hty, rdata_soa := hyr,
        built_before := hb, an_before := ha, built_after := hb2, an_after := ha,
        ns_after := rfl, sent_eq := rfl, sent_ttl := ?_, rcode_eq := e1, aa_eq := e2 }⟩
      · rw [hrs']; exact UScalar.eq_of_val_eq hrz
      · show (fin32 _).val = _
        rw [← httlv]; rfl

end DnsResponderLookupAbsent

import DnsEngine.Lemmas.Responder.Lookup.Negative.Walk
import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname

/-! # A name the zone does not hold: the closest encloser and its wildcard

`Server::absent` walks up from a name the zone does not hold, label by label,
to the first ancestor that exists (the closest encloser, RFC 4592 2.2.1), and
answers from the wildcard below it, or with NXDOMAIN when there is none (RFC
1034 4.3.2 step 3c, 4.3.3).

* `closest_spec`: `Server::closest` stages `*` before the closest encloser,
  which is the spec's wildcard source `*.<m.drop k>`; when the zone holds it,
  the wildcard answers (`WildOut`), otherwise NXDOMAIN (`NxOut`).
* `absent_loop_spec`: the ancestor `absent` stops at is the first one the
  zone holds; with none, NXDOMAIN.
* `absent_spec`: the same against the zone's spec names: the wildcard
  answers exactly when the name has a `WildcardSource`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupNegative

namespace DnsResponderLookupAbsent

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-! ## What the branches give -/

/-- What `wildcard` gives for the name `m` from the wildcard name `src` of
zone `z` (the conclusion of `wildcard_loop_spec`): on `Done`, the answer
section `A0` and the RRs of the rows at `src` the QTYPE selects, and their
CNAME, each with `m` as owner, NOERROR and AA kept; on `Next`, the same and
the CNAME's target. -/
def WildOut (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (z : Usize) (qtype : U16) (cname : Bool) (src m : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool)
    (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (r = .Ok .Done → ∃ L', Built MI s' rp' L' ∧ Inv MI config held .Extra s' rp' ∧
    rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0 ∧ WildAn MI s' z qtype cname src m A0 L'.an ∧
    (∀ j y, AtSrc MI s' z qtype cname src j y → ∃ x ∈ L'.an, Dns.SameRR x { y with «name» := m }) ∧
    (qtype.val ≠ 5 → qtype.val ≠ 255 → ∀ j y, AtSrc MI s' z qtype cname src j y → y.type.val ≠ 5)) ∧
  (∀ a l, r = .Ok (.Next a l) → ∃ t L', NameIs MI s' rp' a l t ∧ Inv MI config held .Answer s' rp' ∧
    Built MI s' rp' L' ∧ rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0 ∧
    WildAn MI s' z qtype cname src m A0 L'.an ∧
    (∀ j y, AtSrc MI s' z qtype cname src j y → ∃ x ∈ L'.an, Dns.SameRR x { y with «name» := m }) ∧
    qtype.val ≠ 5 ∧ qtype.val ≠ 255 ∧
    ∃ j y, AtSrc MI s' z qtype cname src j y ∧ y.type.val = 5 ∧ y.rdata = .cname t)

/-- `WildOut` with the CNAME switch `wildcard` computes at the wildcard name
`src`: true exactly when no RRset of the QTYPE beside a CNAME is at `src`
(`beside_answers`, RFC 4592 3.3.3 with RFC 1034 4.3.2 step 3a "Otherwise"). -/
def WildC (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (src m : Dns.Name) (A0 : List Dns.RR)
    (aa0 : Bool) (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  ∃ cname, (cname = true ↔ ¬ DnsResponderLookupExact.BesideAt (recordRows MI s) (octetsOf MI s) z qtype src) ∧
    WildOut MI config held z qtype cname src m A0 aa0 r s' rp'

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
    refine h j' y' ⟨hj', hy', hrz, ⟨hyn, Or.inl ?_⟩⟩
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
    (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (src m : Dns.Name) (A0 : List Dns.RR)
    (aa0 : Bool) (e : responder.resolve.Full) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    WildC MI config held s z qtype src m A0 aa0 (.Err e) s' rp' := by
  classical
  exact ⟨decide (¬ DnsResponderLookupExact.BesideAt (recordRows MI s) (octetsOf MI s) z qtype src),
    decide_eq_true_iff, ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩⟩

/-- What `nxdomain` gives when it completes the answer (the conclusion of
`nxdomain_spec`): the answer section `A` kept, NXDOMAIN, AA kept; it never
goes on to another name. -/
def NxOut (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (A : List Dns.RR) (aa0 : Bool) (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (r = .Ok .Done → AInv MI config held .Authority A s' rp' ∧ rp'.rcode = responder.write.NXDOMAIN ∧
    rp'.aa = aa0) ∧ (∀ a l, r ≠ .Ok (.Next a l))

theorem wildOut_err (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (z : Usize) (qtype : U16) (cname : Bool) (src m : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool)
    (e : responder.resolve.Full) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    WildOut MI config held z qtype cname src m A0 aa0 (.Err e) s' rp' :=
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
  ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
    ((recordRows MI s)[j]'hj).zone = z ∧ Dns.Name.AtOrBelow y.name n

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
    have := hiff.mpr (fun j hj y hy hz hab => hno ⟨j, hj, y, ⟨hy, hz, hab⟩⟩)
    rw [ht] at this; cases this
  · rintro ⟨j, hj, y, ⟨hy, hz, hab⟩⟩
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
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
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
  have _hs11 := hI; have hg := _hs11.good; have hd := _hs11.data; obtain ⟨L, hb, hf, _hr12⟩ := _hs11.rows
  obtain ⟨ho, ha⟩ := _hr12
  obtain ⟨hg', hd'⟩ := keeps_good MI hm.keeps hg
  exact {
    good := hg',
    data := (by rw [hd', hd]),
    rows := ⟨L, built_staged hb hshape hm hle, hf, ⟨ho, ha⟩⟩ }

/-! ## Names in the stage -/

theorem take_drop_of_take {α : Type} {x y : List α} {p a l : Nat} (h : x.take p = y.take p)
    (hal : a + l ≤ p) : (x.drop a).take l = (y.drop a).take l := by
  have e : x.take (a + l) = y.take (a + l) := by
    have h1 : (x.take p).take (a + l) = (y.take p).take (a + l) := by rw [h]
    simpa [List.take_take, Nat.min_eq_left hal] using h1
  have e2 := congrArg (List.drop a) e
  simpa [List.drop_take] using e2

theorem at_len {w : Dns.Bytes} {p : Nat} {b : Dns.Bytes} (h : Dns.Wire.At w p b) (hb : 0 < b.length) :
    p + b.length ≤ w.length := by
  obtain ⟨post, hp⟩ := h
  have := congrArg List.length hp
  simp only [List.length_drop, List.length_append] at this
  omega

theorem flat_pos (n : Dns.Name) : 0 < n.flat.length := by simp [flat_eq]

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

/-! ## `closest` -/

/-- `Server::closest` at the ancestor `m.drop k` of the name `m`, staged at
`at_` (in place, `ancestor`): it stages `*` before the ancestor's labels,
the spec's wildcard source `*.<m.drop k>` (RFC 4592 2.2.1), and answers
from the wildcard when zone `z` holds that name (`wildcard`), with NXDOMAIN
otherwise, the stage as it was. -/
theorem closest_spec (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (hrc : rp.rcode = responder.write.NOERROR) (z : Usize) (hz : z.val < s.zones_len.val)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (k : Nat) (hk0 : 0 < k)
    (hkl : k ≤ m.length) (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (rest : Dns.Bytes) (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (ancestor : Usize)
    (hanc : (st.val.drop ancestor.val).map u8b = Dns.Name.flat (m.drop k) ++ rest) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z (at_, len) ancestor ask = ok (r, s', rp')) :
    (Occupied MI s z (Dns.wildcardLabel :: m.drop k) →
      WildC MI config held s z rp.qtype (Dns.wildcardLabel :: m.drop k) m A rp.aa r s' rp') ∧
    (¬ Occupied MI s z (Dns.wildcardLabel :: m.drop k) → NxOut MI config held A rp.aa r s' rp') := by
  set src : Dns.Name := Dns.wildcardLabel :: m.drop k with hsrc
  obtain ⟨hsv, hsfl⟩ := valid_star hm.1 hk0 hkl
  -- lengths
  have hstg : rp.staged.val ≤ st.length := by
    obtain ⟨L, ⟨st0, rows, _hba⟩, -⟩ := hI.rows
    have hst' := _hba.stage_ref; have hstg := _hba.staged_le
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
  obtain ⟨t1, st1, hs1, _hr10⟩ := stage_prefix MI hlaw s rp x _ _ st hst hstg h1
  obtain ⟨hst1, hl1', hc1⟩ := _hr10
  rcases hc1 with ⟨rfl, -, -⟩ | ⟨rfl, -, hroom1, ⟨i1, hi1v, hrp1, hP1⟩⟩
  · simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => wildC_err .., fun _ => nxOut_err ..⟩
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
    exact ⟨fun _ => wildC_err .., fun _ => nxOut_err ..⟩
  try simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw _ _ _ _ _ le_rfl Ls hL1 h2
  have hsh2 := stage_again_shape MI hlaw _ _ _ _ h2
  obtain ⟨t2, st2, i2, _hsap⟩ :=
    stage_again_prefix MI hlaw _ _ ancestor rst st1 hst1 h2
  have hs2 := _hsap.server_eq; have hst2 := _hsap.stage_ref; have hl2' := _hsap.len_eq; have ha2 := _hsap.at_eq
  have hrp2 := _hsap.reply_eq; have hi2v := _hsap.staged_val; have hfit2 := _hsap.src_le; have hi2le := _hsap.dst_le
  have hP2 := _hsap.prefix_eq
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
  obtain ⟨restS, hrestS⟩ := drop_of_at hstar
  have hocc := name_exists_occ MI hlaw (I2.good.toW MI none) z st2 rp.staged src restS hsv hrestS hb2
  split at h
  · rename_i hbt
    have hocc' : Occupied MI s z src := hocc.mp hbt
    refine ⟨fun _ => ?_, fun hn => absurd hocc' hn⟩
    obtain ⟨L, hbL, _, _hr9⟩ := I2.rows; obtain ⟨-, haL⟩ := _hr9
    unfold responder.resolve.Server.wildcard at h
    obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
    obtain ⟨bb', hbb', hbiff⟩ := DnsResponderLookupExact.beside_answers_spec MI hlaw I2.good z rp.staged rp.qtype src
      (rp := { rp with staged := i2 }) hsv (fun st' h' => by rw [hst2, ok.injEq] at h'; subst h'; exact hstar)
    rw [hbb', ok.injEq] at hbb; subst hbb
    refine ⟨!bb', ⟨fun h1 hB => ?_, fun h1 => ?_⟩, ?_⟩
    · rw [hbiff.mpr hB] at h1; simp at h1
    · cases hbb : bb'
      · rfl
      · exact absurd (hbiff.mp hbb) h1
    exact wildcard_loop_spec MI hlaw z at_ len rp.staged rp.qtype (!bb') m src A rp.aa _ _ _ none 0#i32 0#usize
      r s' rp' L le_rfl I2.toInv hbL hz hrc rfl hm2n (fun st' h' => by
        rw [hst2, ok.injEq] at h'; subst h'; exact hstar) hsv ⟨[], by rw [haL]; simp, by simp⟩
      (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun _ j hj => absurd hj (Nat.not_lt_zero _))
      (by simp) (fun a l h => by cases h) (fun _ _ _ j hj => absurd hj (Nat.not_lt_zero _)) h
  · rename_i hbf
    have hno : ¬ Occupied MI s z src := fun ho => hbf (hocc.mpr ho)
    refine ⟨fun ho => absurd ho hno, fun _ => ?_⟩
    have I3 : AInv MI config held .Answer A { s with arenas := { s.arenas with stage := t2 } } rp :=
      ainv_staged hI ⟨t2, rfl, Or.inl ⟨rfl, rfl⟩⟩ {
        keeps := hm12.keeps,
        staged := le_rfl,
        qname_len := rfl,
        echo := rfl,
        qtype := rfl,
        qclass := rfl,
        opt := rfl,
        room := hm12.keeps.room (le_refl _) }
        (fun st' h' => by rw [hst, ok.injEq] at h'; subst h'; exact hstg)
    exact nxdomain_spec MI hlaw I3 z at_ len hz ask h

/-! ## `absent` -/

/-- What `absent` gives for the name `m` of zone `z`: the first ancestor
`m.drop k` the zone holds, and the wildcard below it (`WildOut`) or NXDOMAIN
(`NxOut`) as the zone holds it or not; or no such ancestor, and NXDOMAIN. -/
def AbsentOut (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (m : Dns.Name) (A : List Dns.RR)
    (aa0 : Bool) (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (∃ k, 0 < k ∧ k ≤ m.length ∧ Occupied MI s z (m.drop k) ∧
    (∀ j, 0 < j → j < k → ¬ Occupied MI s z (m.drop j)) ∧
    (Occupied MI s z (Dns.wildcardLabel :: m.drop k) →
      WildC MI config held s z qtype (Dns.wildcardLabel :: m.drop k) m A aa0 r s' rp') ∧
    (¬ Occupied MI s z (Dns.wildcardLabel :: m.drop k) → NxOut MI config held A aa0 r s' rp')) ∨
  ((∀ k, 0 < k → k ≤ m.length → ¬ Occupied MI s z (m.drop k)) ∧ NxOut MI config held A aa0 r s' rp')

/-- `absent`'s loop over the ancestors `m.drop j`, `m.drop (j+1)`, ... of
the name `m`: it stops at the first one zone `z` holds (the closest
encloser, RFC 4592 2.2.1). -/
theorem absent_loop_spec (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (st : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) (m : Dns.Name) (rest : Dns.Bytes)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hrest : (st.val.drop at_.val).map u8b = m.flat ++ rest) (hlab : labels.val = m.length) :
    ∀ n (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ n → 1 ≤ j.val →
      AInv MI config held .Answer A s rp → rp.rcode = responder.write.NOERROR → NameIs MI s rp at_ len m →
      (∀ k, 0 < k → k < j.val → ¬ Occupied MI s z (m.drop k)) →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask st labels j = ok (r, s', rp') →
      AbsentOut MI config held s z rp.qtype m A rp.aa r s' rp' := by
  intro n
  induction n with
  | zero =>
    intro rp j r s' rp' hn hj1 hI hrc hm hprev h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    exact Or.inr ⟨fun k hk0 hkl => hprev k hk0 (by omega), nxdomain_spec MI hlaw hI z at_ len hz ask h⟩
  | succ n ih =>
    intro rp j r s' rp' hn hj1 hI hrc hm hprev h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · rename_i hjl
      have hjv : j.val ≤ labels.val := by scalar_tac
      obtain ⟨anc, hanc, h⟩ := bind_eq_ok h
      obtain ⟨pos, hpos, hposd⟩ := skip_spec st at_ j m rest (by omega) hm.1.1 hrest
      rw [hpos, ok.injEq] at hanc; subst hanc
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hocc := name_exists_occ MI hlaw (hI.good.toW MI none) z st pos (m.drop j.val) rest
        (valid_drop hm.1 _) hposd hb
      split at h
      · rename_i hbt
        exact Or.inl ⟨j.val, by omega, by omega, ⟨hocc.mp hbt, hprev, closest_spec MI hlaw hI hrc z hz at_ len m hm j.val (by omega) (by omega) st hst rest hrest pos
            hposd ask h⟩⟩
      · rename_i hbf
        obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
        have := add_one_val hj1
        refine ih rp j1 r s' rp' (by omega) (by omega) hI hrc hm (fun k hk0 hkj => ?_) h
        rcases Nat.lt_or_ge k j.val with hk | hk
        · exact hprev k hk0 hk
        · have hkj' : k = j.val := by omega
          subst hkj'
          exact fun ho => hbf (hocc.mpr ho)
    · rename_i hjl
      have hjv : labels.val < j.val := by scalar_tac
      exact Or.inr ⟨fun k hk0 hkl => hprev k hk0 (by omega), nxdomain_spec MI hlaw hI z at_ len hz ask h⟩

/-- `absent` on the name `m` staged at `at_`. -/
theorem absent_spec (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held .Answer A s rp)
    (hrc : rp.rcode = responder.write.NOERROR) (z : Usize) (hz : z.val < s.zones_len.val)
    (at_ len : Usize) (m : Dns.Name) (hm : NameIs MI s rp at_ len m) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    AbsentOut MI config held s z rp.qtype m A rp.aa r s' rp' := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨labels, hlab, h⟩ := bind_eq_ok h
  obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 st hst)
  obtain ⟨lv, hlv, hlvv⟩ := DnsEngineNames.zones_labels_rfc st at_ m rest hm.1 hrest
  rw [hlv, ok.injEq] at hlab; subst hlab
  exact absent_loop_spec MI hlaw s z at_ len ask st lv hz m rest hst hrest hlvv _ rp 1#usize r s' rp' le_rfl
    (by simp) hI hrc hm (fun k hk0 hk1 => absurd hk1 (by simp; omega)) h

/-! ## Against the zone's names -/

theorem occupied_iff (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) (n : Dns.Name) :
    Occupied MI s z n ↔
      (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 n := by
  rw [nameExists_iff MI hg z.val hzl n]
  constructor
  · rintro ⟨j, hj, y, ⟨hy, hz, hb⟩⟩
    exact ⟨j, hj, y, ⟨hy, by rw [hz], hb⟩⟩
  · rintro ⟨j, hj, y, ⟨hy, hz, hb⟩⟩
    exact ⟨j, hj, y, ⟨hy, UScalar.eq_of_val_eq hz, hb⟩⟩

/-- `AbsentOut` against the zone's names: for a name `m` the zone contains
and does not hold, the wildcard answers from the name's `WildcardSource`
when it has one (RFC 4592 2.2.1, 3.3.1), and otherwise the answer is
NXDOMAIN (RFC 1034 4.3.2 step 3c). -/
theorem absentOut_source (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Usize)
    (hzl : z.val < (zoneRows MI s).length) {qtype : U16} {m : Dns.Name} {A : List Dns.RR} {aa0 : Bool}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hc : (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.Contains m)
    (hnx : ¬ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1.NameExists
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 m)
    (h : AbsentOut MI config held s z qtype m A aa0 r s' rp') :
    (∃ src, Dns.WildcardSource (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 m src ∧
      WildC MI config held s z qtype src m A aa0 r s' rp') ∨
    ((¬ ∃ src, Dns.WildcardSource (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.1
        (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hzl)).2.2 m src) ∧
      NxOut MI config held A aa0 r s' rp') := by
  have ho := occupied_iff MI hg z hzl
  rcases h with ⟨k, hk0, hkl, ⟨hocc, hprev, hw, hn⟩⟩ | ⟨hnone, hnx'⟩
  · by_cases hs : Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · exact Or.inl ⟨_, ⟨hc, hnx, k, ⟨hk0, hkl, (ho _).mp hocc, ⟨fun j h0 hjk hx => hprev j h0 hjk ((ho _).mpr hx), rfl, (ho _).mp hs⟩⟩⟩, hw hs⟩
    · refine Or.inr ⟨fun ⟨src, hws⟩ => ?_, hn hs⟩
      obtain ⟨_, _, k', _hr7⟩ := hws; obtain ⟨hk'0, hk'l, hex', _hr8⟩ := _hr7
      obtain ⟨hnot', rfl, hsrc'⟩ := _hr8
      rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
      · exact hprev k' hk'0 hlt ((ho _).mpr hex')
      · subst heq; exact hs ((ho _).mpr hsrc')
      · exact hnot' k hk0 hgt ((ho _).mp hocc)
  · refine Or.inr ⟨fun ⟨src, hws⟩ => ?_, hnx'⟩
    obtain ⟨_, _, k', _hr6⟩ := hws; obtain ⟨hk'0, hk'l, hex', -⟩ := _hr6
    exact hnone k' hk'0 hk'l ((ho _).mpr hex')

/-! ## The SOA of a negative answer (RFC 2308 3) -/

theorem usize_add_small (a k : Usize) (h : a.val + k.val ≤ Usize.max) :
    ∃ c : Usize, a + k = ok c ∧ c.val = a.val + k.val := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec' (UScalar.add_spec (x := a) (y := k) (by scalar_tac))
  exact ⟨c, hc, by simpa using hcv⟩

theorem shl_val (b : U8) (n : Nat) (hn : n ≤ 24) (v : U32)
    (hv : v.val = (UScalar.cast .U32 b).val <<< n % UScalar.size .U32) : v.val = b.val <<< n := by
  have hb : b.val < 256 := by scalar_tac
  have hc : (UScalar.cast .U32 b).val = b.val := by scalar_tac
  have hsize : UScalar.size .U32 = 4294967296 := by rw [UScalar.size_def]; decide
  rw [hv, hc, hsize]
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  have : 2 ^ n ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hn
  have h24 : (2 : Nat) ^ 24 = 16777216 := by norm_num
  have := Nat.mul_le_mul_left b.val this
  omega

/-- `be32`: the 32-bit number in network order at `at_` (RFC 1035 2.3.2). -/
theorem be32_spec (x : Slice U8) (at_ : Usize) (h : at_.val + 4 ≤ x.val.length) :
    ∃ v : U32, responder.resolve.be32 x at_ = ok v ∧
      v.val = (x.val[at_.val]!).val * 16777216 + (x.val[at_.val + 1]!).val * 65536 +
        (x.val[at_.val + 2]!).val * 256 + (x.val[at_.val + 3]!).val := by
  have hmax : x.val.length ≤ Usize.max := by have := x.property; scalar_tac
  have e1 : (1#usize : Usize).val = 1 := rfl
  have e2 : (2#usize : Usize).val = 2 := rfl
  have e3 : (3#usize : Usize).val = 3 := rfl
  obtain ⟨a1, ha1, ha1v⟩ := usize_add_small at_ 1#usize (by omega)
  obtain ⟨a2, ha2, ha2v⟩ := usize_add_small at_ 2#usize (by omega)
  obtain ⟨a3, ha3, ha3v⟩ := usize_add_small at_ 3#usize (by omega)
  rw [e1] at ha1v; rw [e2] at ha2v; rw [e3] at ha3v
  have hb0 : (x.val[at_.val]!).val < 256 := by scalar_tac
  have hb1 : (x.val[a1.val]!).val < 256 := by scalar_tac
  have hb2 : (x.val[a2.val]!).val < 256 := by scalar_tac
  have hb3 : (x.val[a3.val]!).val < 256 := by scalar_tac
  have hc3 : (UScalar.cast .U32 (x.val[a3.val]!)).val = (x.val[a3.val]!).val := by scalar_tac
  obtain ⟨s0, hs0, hs0v, -⟩ := ok_of_spec' (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U32 (x.val[at_.val]!)) (y := 24#i32) (size := UScalar.size .U32)
    (by decide) (by decide) rfl)
  obtain ⟨s1, hs1, hs1v, -⟩ := ok_of_spec' (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U32 (x.val[a1.val]!)) (y := 16#i32) (size := UScalar.size .U32)
    (by decide) (by decide) rfl)
  obtain ⟨s2, hs2, hs2v, -⟩ := ok_of_spec' (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U32 (x.val[a2.val]!)) (y := 8#i32) (size := UScalar.size .U32)
    (by decide) (by decide) rfl)
  rw [show (24#i32).toNat = 24 by decide] at hs0v
  rw [show (16#i32).toNat = 16 by decide] at hs1v
  rw [show (8#i32).toNat = 8 by decide] at hs2v
  have hs0v' := shl_val _ 24 le_rfl s0 hs0v
  have hs1v' := shl_val _ 16 (by omega) s1 hs1v
  have hs2v' := shl_val _ 8 (by omega) s2 hs2v
  refine ⟨((s0 ||| s1) ||| s2) ||| UScalar.cast .U32 (x.val[a3.val]!), ?_, ?_⟩
  · unfold responder.resolve.be32
    simp only [DnsResponderRead.octet_spec x at_ (by omega), ha1, DnsResponderRead.octet_spec x a1 (by omega),
      ha2, DnsResponderRead.octet_spec x a2 (by omega), ha3, DnsResponderRead.octet_spec x a3 (by omega),
      lift, bind_ok, hs0, hs1, hs2]
  · rw [UScalar.val_or, UScalar.val_or, UScalar.val_or, hs0v', hs1v', hs2v', hc3, Nat.or_assoc, Nat.or_assoc,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by simp only [Nat.reducePow]; omega),
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 16) (by simp only [Nat.shiftLeft_eq, Nat.reducePow]; omega),
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 24) (by simp only [Nat.shiftLeft_eq, Nat.reducePow]; omega)]
    simp only [Nat.shiftLeft_eq, Nat.reducePow]
    rw [ha1v, ha2v, ha3v]
    omega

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
  have hfits := (DnsResponderStore.rowOk_rrFits hrow hlim).1.2.2.1
  rw [h6, rdataFormat_soa] at hfits
  cases hr : y.rdata
  case soa mn rn ser rf rt ex mi => exact ⟨mn, rn, ser, ⟨rf, rt, ex, ⟨mi, rfl⟩⟩⟩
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
  have _hs4 := hI; have hg := _hs4.good; have hd := _hs4.data; obtain ⟨L, hb, hf, _hr5⟩ := _hs4.rows
  obtain ⟨ho, ha⟩ := _hr5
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
  unfold responder.resolve.Server.negative at h
  obtain ⟨zr, hzr', h⟩ := bind_eq_ok h
  rw [hzr, ok.injEq] at hzr'; subst hzr'
  obtain ⟨row, hrow', h⟩ := bind_eq_ok h
  rw [hrec, ok.injEq] at hrow'; subst hrow'
  obtain ⟨oc', hoc', h⟩ := bind_eq_ok h
  rw [hoc, ok.injEq] at hoc'; subst hoc'
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  have hiv := DnsResponderStore.add_val hi
  have hi1v := DnsResponderStore.sub_val hi1
  have hi1v' : i1.val = ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).data.val +
      ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).data_len.val - 4 := by
    have : (4#usize : Usize).val = 4 := rfl
    omega
  rw [← hi1v'] at hat
  obtain ⟨hfit, hval⟩ := bytes_of_at oc.val i1.val mi.val mi.isLt hat
  obtain ⟨mnv, hmnv, hmnvv⟩ := be32_spec oc i1 hfit
  obtain ⟨mn', hmn', h⟩ := bind_eq_ok h
  rw [hmnv, ok.injEq] at hmn'; subst hmn'
  have hmin : mnv.val = mi.val := by rw [hmnvv]; exact hval
  obtain ⟨cl, hcl, h⟩ := bind_eq_ok h
  have hclv : cl.val = Dns.ttlClamp mi.val := by
    unfold Dns.ttlClamp
    rw [show (2 : Nat) ^ 31 = 2147483648 by norm_num]
    split at hcl
    · rename_i hlt
      rw [ok.injEq] at hcl; subst hcl
      have : mnv.val < 2147483648 := by scalar_tac
      split <;> omega
    · rename_i hlt
      rw [ok.injEq] at hcl; subst hcl
      have : ¬ mnv.val < 2147483648 := by scalar_tac
      have h0 : (0#u32 : U32).val = 0 := rfl
      split <;> omega
  obtain ⟨ttl, httl, h⟩ := bind_eq_ok h
  have hrt := hrow.ttl
  have hyttl : y.ttl = ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).ttl.val := by
    obtain ⟨-, -, htl⟩ := DnsResponderStore.rrOf_fields hrow.rr
    unfold Dns.RR.ttl
    rw [htl]
    have hv : (fin32 ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).ttl).val =
        ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).ttl.val := rfl
    simp only [hv, hrt, ↓reduceIte]
  have httlv : ttl.val = min y.ttl (Dns.ttlClamp mi.val) := by
    rw [hyttl, ← hclv]
    split at httl
    · rename_i hlt
      rw [ok.injEq] at httl; subst httl
      have : ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).ttl.val < cl.val := by scalar_tac
      omega
    · rename_i hlt
      rw [ok.injEq] at httl; subst httl
      have : ¬ ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil).ttl.val < cl.val := by scalar_tac
      omega
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have hb' : Built MI s { rp with rcode := rcode } L := hb.withHead rfl rfl rfl rfl rfl rfl
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
    ⟨hg0, he0⟩ (fun a l h => by cases h) h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have hr1 := branch_cont hcf
    obtain ⟨hil', y', hy', _hr1⟩ := hadd _ hr1; obtain ⟨hb1, -, -⟩ := _hr1
    have hyy : y' = y := by
      rw [hrow.rr] at hy'; exact (Option.some.inj hy').symm
    subst hyy
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, s2⟩, hp, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hi2v := DnsResponderStore.add_val hi2
    have hnv := DnsResponderStore.sub_val hn
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hbN : Built MI s1 rp1 { L with ns := L.ns ++ [{ y' with «name» := y'.name }] } := by
      have := hb1; simp only [Secs.add] at this; exact this
    have hb2 := built_ttl MI hlaw hbN hg0 he0 n (by omega) ttl hr2 hp
    refine ⟨{
      hzl := hzl, hsl := hil, rr := y', mname := mn, rname := rn,
      serial := ser, refresh := rf, retry := rt, expire := ex, minimum := mi,
      before := L, after := _, sent := _,
      rr_eq := hrow.rr, zone_eq := ?_, type_soa := hty, rdata_soa := hyr,
      built_before := hb, an_before := ha, built_after := hb2, an_after := ha,
      ns_after := rfl, sent_eq := rfl, sent_ttl := ?_, rcode_eq := e1, aa_eq := e2 }⟩
    · rw [hrs']; exact UScalar.eq_of_val_eq hrz
    · show (fin32 ttl).val = _
      rw [← httlv]; rfl
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, -, -⟩ := h
    cases h0


end DnsResponderLookupAbsent

import DnsEngine.Lemmas.Responder.Lookup.Negative
import DnsEngine.Lemmas.Responder.Lookup.Exact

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
    obtain ⟨-, r, hr, y', hy', hrz, hrk, hyn⟩ := hB
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hr
    refine h j' y' ⟨hj', hy', hrz, hyn, Or.inl ?_⟩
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
    have := hiff.mpr (fun j hj y hy hz hab => hno ⟨j, hj, y, hy, hz, hab⟩)
    rw [ht] at this; cases this
  · rintro ⟨j, hj, y, hy, hz, hab⟩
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
  obtain ⟨st, rows, hst, hrows, hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  obtain ⟨st', hst', hl, htk⟩ := hm.keeps.stage hst
  have hi := hm.staged
  have hp : st.val.take rp.staged.val <+: st'.val.take rp'.staged.val := by
    rw [← htk]
    have : st'.val.take rp.staged.val = (st'.val.take rp'.staged.val).take rp.staged.val := by
      rw [List.take_take, Nat.min_eq_left (by simpa using hi)]
    rw [this]; exact List.take_prefix _ _
  obtain ⟨t, rfl, hc⟩ := hshape
  rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩
  · exact ⟨st', rows, hst', hrows, by rw [hl]; exact hle st hst, hA, hN, hG, hE, hcnt,
      forall₂_prefix hp fA, forall₂_prefix hp fN, forall₂_prefix hp fG, forall₂_prefix hp fE⟩
  · exact ⟨st', rows, hst', hrows, by rw [hl]; exact hle st hst, hA, hN, hG, hE, hcnt,
      forall₂_prefix hp fA, forall₂_prefix hp fN, forall₂_prefix hp fG, forall₂_prefix hp fE⟩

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
  obtain ⟨hg, hd, L, hb, hf, ho, ha⟩ := hI
  obtain ⟨hg', hd'⟩ := keeps_good MI hm.keeps hg
  exact ⟨hg', by rw [hd', hd], L, built_staged hb hshape hm hle, hf, ho, ha⟩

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
  obtain ⟨restS, hrestS⟩ := drop_of_at hstar
  have hocc := name_exists_occ MI hlaw (I2.good.toW MI none) z st2 rp.staged src restS hsv hrestS hb2
  split at h
  · rename_i hbt
    have hocc' : Occupied MI s z src := hocc.mp hbt
    refine ⟨fun _ => ?_, fun hn => absurd hocc' hn⟩
    obtain ⟨L, hbL, -, -, haL⟩ := I2.rows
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
      ainv_staged hI ⟨t2, rfl, Or.inl ⟨rfl, rfl⟩⟩ ⟨hm12.keeps, le_rfl, rfl, rfl, rfl, rfl, rfl, hm12.keeps.room (le_refl _)⟩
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
        exact Or.inl ⟨j.val, by omega, by omega, hocc.mp hbt, hprev,
          closest_spec MI hlaw hI hrc z hz at_ len m hm j.val (by omega) (by omega) st hst rest hrest pos
            hposd ask h⟩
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
  · rintro ⟨j, hj, y, hy, hz, hb⟩
    exact ⟨j, hj, y, hy, by rw [hz], hb⟩
  · rintro ⟨j, hj, y, hy, hz, hb⟩
    exact ⟨j, hj, y, hy, UScalar.eq_of_val_eq hz, hb⟩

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
  rcases h with ⟨k, hk0, hkl, hocc, hprev, hw, hn⟩ | ⟨hnone, hnx'⟩
  · by_cases hs : Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · exact Or.inl ⟨_, ⟨hc, hnx, k, hk0, hkl, (ho _).mp hocc,
        fun j h0 hjk hx => hprev j h0 hjk ((ho _).mpr hx), rfl, (ho _).mp hs⟩, hw hs⟩
    · refine Or.inr ⟨fun ⟨src, hws⟩ => ?_, hn hs⟩
      obtain ⟨-, -, k', hk'0, hk'l, hex', hnot', rfl, hsrc'⟩ := hws
      rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
      · exact hprev k' hk'0 hlt ((ho _).mpr hex')
      · subst heq; exact hs ((ho _).mpr hsrc')
      · exact hnot' k hk0 hgt ((ho _).mp hocc)
  · refine Or.inr ⟨fun ⟨src, hws⟩ => ?_, hnx'⟩
    obtain ⟨-, -, k', hk'0, hk'l, hex', -⟩ := hws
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
  case soa mn rn ser rf rt ex mi => exact ⟨mn, rn, ser, rf, rt, ex, mi, rfl⟩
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
theorem negative_soa (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (hph : rank ph ≤ rank .Authority) (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (.Ok (), s', rp')) :
    ∃ (hzl : z.val < (zoneRows MI s).length)
      (hsl : ((zoneRows MI s)[z.val]'hzl).soa.val < (recordRows MI s).length) (y : Dns.RR)
      (mn rn : Dns.Name) (ser rf rt ex mi : Fin (2 ^ 32)) (L L' : Secs) (sent : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hsl) = some y ∧
      ((recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hsl).zone = z ∧
      y.type.val = Dns.RRType.soa ∧ y.rdata = .soa mn rn ser rf rt ex mi ∧
      Built MI s rp L ∧ L.an = A ∧ Built MI s' rp' L' ∧ L'.an = A ∧ L'.ns = L.ns ++ [sent] ∧
      sent = { y with ttlRaw := sent.ttlRaw } ∧ sent.ttlRaw.val = min y.ttl (Dns.ttlClamp mi.val) ∧
      rp'.rcode = rcode ∧ rp'.aa = rp.aa := by
  obtain ⟨hg, hd, L, hb, hf, ho, ha⟩ := hI
  have ho' : L.Open .Authority := open_mono ho hph
  obtain ⟨hg0, he0⟩ := ho'
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, hrs, hrz, hrk, -, -⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hsoa : ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val < s.records_len.val := by
    have := (List.getElem?_eq_some_iff.mp hrs).1
    rw [DnsResponderStore.recordRows_length MI (hg.toW MI none)] at this; exact this
  obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) _ hsoa
  have hrs' : (recordRows MI s)[((zoneRows MI s)[z.val]'hzl).soa.val]'hil = rs :=
    Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hrs)
  have hlim := hg.sizes.octets
  obtain ⟨mn, rn, ser, rf, rt, ex, mi, hyr⟩ := soa_rdata hrow hlim (by rw [hrs']; exact hrk)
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
  have hb' : Built MI s { rp with rcode := rcode } L := hb
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
    ⟨hg0, he0⟩ (fun a l h => by cases h) h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have hr1 := branch_cont hcf
    obtain ⟨hil', y', hy', hb1, -, -⟩ := hadd _ hr1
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
    refine ⟨hzl, hil, y', mn, rn, ser, rf, rt, ex, mi, L, _, _, hrow.rr, ?_, hty, hyr, hb, ha, hb2, ha,
      rfl, rfl, ?_, e1, e2⟩
    · rw [hrs']; exact UScalar.eq_of_val_eq hrz
    · show (fin32 ttl).val = _
      rw [← httlv]; rfl
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, -, -⟩ := h
    cases h0

/-! ## The answer section only grows

Every step of the lookup keeps the RRs already in the answer section at its
front: `AG A0` is `AInv` for some answer section that starts with `A0`. -/

/-- `AInv` with an answer section that starts with `A0`. -/
def AG (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (ph : responder.resolve.Part) (A0 : List Dns.RR) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop :=
  ∃ A, AInv MI config held ph A s rp ∧ A0 <+: A

theorem AG.mono {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {p q : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held p A0 s rp) (hpq : rank p ≤ rank q) :
    AG MI config held q A0 s rp := by
  obtain ⟨A, hA, hp⟩ := h; exact ⟨A, hA.mono hpq, hp⟩

theorem AG.head {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held ph A0 s rp) (c : U16) (a b : Bool) :
    AG MI config held ph A0 s { rp with rcode := c, aa := a, blocked := b } := by
  obtain ⟨A, hA, hp⟩ := h; exact ⟨A, hA.head c a b, hp⟩

theorem AG.of_ainv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held ph A s rp) : AG MI config held ph A s rp :=
  ⟨A, h, List.prefix_refl _⟩

theorem AG.trans {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held ph A s rp) (hp : A0 <+: A) :
    AG MI config held ph A0 s rp := by
  obtain ⟨A', hA, hp'⟩ := h; exact ⟨A', hA, hp.trans hp'⟩

theorem res_out {Q : Prop} {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _
      (core.convert.FromSame responder.resolve.Full) r = ok r1) :
    (r1 = .Ok .Done → Q) ∧ (∀ a l, r1 ≠ .Ok (.Next a l)) := by
  obtain ⟨e, rfl⟩ := from_residual_err h
  exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

theorem ag_negative (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held ph A0 s rp)
    (hph : rank ph ≤ rank .Authority) (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    r = .Ok () → AG MI config held .Authority A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI
  intro hr
  exact ⟨A, ((negative_ainv MI hlaw hA hph z hz rcode h).2 hr).1, hp⟩

theorem ag_additional (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held ph A0 s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    r = .Ok () → AG MI config held .Extra A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI
  intro hr
  exact ⟨A, (additional_ainv MI hlaw hA h).2 hr, hp⟩

theorem ag_add (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (i : Usize) (hi : i.val < s.records_len.val)
    {r : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp .Answer i .Own = ok (r, s', rp')) :
    Moves MI rp.staged.val s rp s' rp' ∧ SameHead rp rp' ∧ ∀ d, r = .Ok d → AG MI config held .Answer A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI
  obtain ⟨hm, hs, hd⟩ := DnsResponderLookupExact.add_answer_ainv MI hlaw hA i hi h
  refine ⟨hm, hs, fun d hdd => ?_⟩
  obtain ⟨-, y, -, hA', -⟩ := hd d hdd
  exact ⟨A ++ [y], hA', hp.trans (List.prefix_append _ _)⟩

/-- `add_once` keeps the answer section at the front. -/
theorem ag_add_once (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (d : Usize) (hd : d.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → AG MI config held .Answer A0 s' rp') := by
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  suffices H : ∀ m (n : Usize) r s' rp', rp.answers.val - n.val ≤ m →
      responder.resolve.Server.add_once_loop MI s rp d row n = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → AG MI config held .Answer A0 s' rp') from H _ 0#usize r s' rp' le_rfl h
  have tail : ∀ {r1 s1 rp1}, responder.resolve.Server.add MI s rp .Answer d .Own = ok (r1, s1, rp1) →
      ∀ {res}, (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), s1, rp1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame responder.resolve.Full) residual
          ok (r1, s1, rp1)) = ok res →
      SameHead rp res.2.2 ∧ (res.1 = .Ok () → AG MI config held .Answer A0 res.2.1 res.2.2) := by
    intro r1 s1 rp1 h1 res h
    obtain ⟨-, hs, hadd⟩ := ag_add MI hlaw hI d hd h1
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq] at h; subst h
      exact ⟨hs, fun _ => hadd _ (branch_cont hcf)⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      rw [ok.injEq] at h; subst h
      exact ⟨hs, fun h => by cases h⟩
  intro m
  induction m with
  | zero =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact tail h1 h
  | succ m ih =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    split at h
    · obtain ⟨r1, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨SameHead.refl rp, fun _ => hI⟩
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih n1 r s' rp' (by omega) h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact tail h1 h

theorem node_loop0_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (A0 : List Dns.RR) (z at_ : Usize) (qtype : U16)
    (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → AG MI config held .Answer A0 s rp → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧ (∀ a l, r ≠ .Ok (.Next a l)) := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hn1 := ag_negative MI hlaw hI (by simp [rank]) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]), fun _ _ h => by cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact res_out hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hn1 := ag_additional MI hlaw hI h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun _ => hn1 (branch_cont hcf), fun _ _ h => by cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact res_out hr2
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop0] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -, hadd⟩ := ag_add MI hlaw hI i hi h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact res_out hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := ag_add_once MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hmv.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact res_out hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_negative MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]), fun _ _ h => by cases h⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact res_out hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_additional MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun _ => hn1 (branch_cont hcf), fun _ _ h => by cases h⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact res_out hr2


theorem node_loop1_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (A0 : List Dns.RR) (z at_ : Usize) (qtype : U16)
    (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → AG MI config held .Answer A0 s rp → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧ (∀ a l, r ≠ .Ok (.Next a l)) := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hn1 := ag_negative MI hlaw hI (by simp [rank]) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]), fun _ _ h => by cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact res_out hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hn1 := ag_additional MI hlaw hI h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun _ => hn1 (branch_cont hcf), fun _ _ h => by cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact res_out hr2
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop1] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -, hadd⟩ := ag_add MI hlaw hI i hi h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact res_out hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := ag_add_once MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hmv.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact res_out hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_negative MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]), fun _ _ h => by cases h⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact res_out hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_additional MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun _ => hn1 (branch_cont hcf), fun _ _ h => by cases h⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact res_out hr2


/-- `node` keeps the answer section at the front: NODATA, the RRs the QTYPE
selects, or the CNAME and its target. -/
theorem node_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → SameHead rp rp' ∧ AG MI config held .Answer A0 s' rp') := by
  have hg : DnsResponderStore.StoreGood MI config s := by obtain ⟨A, hA, -⟩ := hI; exact hA.good
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨h1, h2⟩ := node_loop0_ag MI hlaw A0 z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hI hz h
      exact ⟨h1, fun a l hal => absurd hal (h2 a l)⟩
    · rename_i c
      obtain ⟨m, hmv, -, hmat⟩ := hn
      obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
      obtain ⟨hil, y, hc, hy, -, hk, -⟩ := first_at_some MI hlaw hg z st at_ _ m rest hmv hrest c ho
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, hs1, hadd⟩ := ag_add MI hlaw hI c hc h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨fun h => (by cases h), fun a l hal => ⟨hs1, hadd val (branch_cont hcf)⟩⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨(res_out hr2).1, fun a l hal => absurd hal ((res_out (Q := True) hr2).2 a l)⟩
  · obtain ⟨h1, h2⟩ := node_loop1_ag MI hlaw A0 z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hI hz h
    exact ⟨h1, fun a l hal => absurd hal (h2 a l)⟩

theorem ag_staged {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} (hI : AG MI config held ph A0 s rp)
    {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    AG MI config held ph A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI; exact ⟨A, ainv_staged hA hshape hm hle, hp⟩

theorem stage_octets_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hstg : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp.staged.val ≤ st.length)
    (h : responder.write.Server.stage_octets MI s rp fr len = ok (o, s', rp')) :
    ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }) := by
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  obtain ⟨oc, hoc, -⟩ := DnsResponderStore.octets_ok MI hlaw s
  obtain ⟨t, st', hs, -, -, hc⟩ := stage_octets_prefix MI hlaw s rp fr len st hst (hstg st hst) oc hoc h
  refine ⟨t, hs, ?_⟩
  rcases hc with ⟨ho, hrp, -⟩ | ⟨ho, -, -, i, -, hrp, -⟩
  · exact Or.inl ⟨ho, hrp⟩
  · exact Or.inr ⟨i, ho, hrp⟩

theorem ag_staged_le {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (hI : AG MI config held ph A0 s rp) :
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → rp.staged.val ≤ st.length := by
  intro st hst
  obtain ⟨A, ⟨-, -, L, ⟨st0, rows, hst', -, hstg, -⟩, -⟩, -⟩ := hI
  rw [hst, ok.injEq] at hst'; subst hst'; exact hstg

/-- `push` writes its row after the answer section's rows: the RRs of the
answer section stay at the front. -/
theorem push_prefix (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L)
    (part : responder.resolve.Part) (rec : fictionet_proto_dns.dns_message.Record)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s rp part rec = ok (.Ok (), s', rp')) {L' : Secs}
    (hb' : Built MI s' rp' L') : L.an <+: L'.an ∧ SameHead rp rp' := by
  obtain ⟨st, rows, hst, hrows, hstg, hA, -, -, -, hcnt, fA, -, -, -⟩ := hb
  obtain ⟨t2, rfl, hcase⟩ := push_spec MI hlaw s rp part rec rows hrows h
  rcases hcase with ⟨⟨e, he⟩, -⟩ | ⟨-, i, hi, rfl, hpos, hcnt', n, hn, hrows'⟩
  · cases he
  obtain ⟨st', rows'', hst', hrows'', -, hA', -, -, -, -, fA', -, -, -⟩ := hb'
  have e1 : st' = st := by
    have : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st' := hst'
    rw [hst, ok.injEq] at this; exact this.symm
  subst e1
  rw [hrows', ok.injEq] at hrows''; subst hrows''
  have hbs : (bump part rp i).staged = rp.staged ∧ rp.answers.val ≤ (bump part rp i).answers.val ∧
      SameHead rp (bump part rp i) ∧ rp.answers.val ≤ posOf part rp := by
    cases part <;> refine ⟨rfl, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩ <;> simp only [bump, posOf, countOf] at hi ⊢ <;> omega
  obtain ⟨hst_eq, hans, hsh, hposle⟩ := hbs
  rw [hst_eq] at fA'
  have hsv : (rows.set n rec).val = rows.val.set n.val rec := Slice.set_val_eq rows n rec
  have ht : List.take rp.answers.val ((rows.set n rec).val.slice 0 (bump part rp i).answers.val) =
      rows.val.slice 0 rp.answers.val := by
    simp only [List.slice_zero_j, List.take_take, Nat.min_eq_left hans]
    rw [hsv, List.take_set_of_le (by omega)]
  have f1 := List.forall₂_take rp.answers.val fA'
  rw [ht] at f1
  have hu : ∀ a b b', RowFlat (st'.val.take rp.staged.val) a b → RowFlat (st'.val.take rp.staged.val) a b' →
      b = b' := fun _ _ _ => rowFlat_unique
  have e2 := forall₂_unique hu fA f1
  refine ⟨?_, hsh⟩
  rw [e2]; exact List.take_prefix _ _

/-- `dname` keeps the answer section at the front: the DNAME, then the
CNAME made from it (RFC 6672 3.1), or YXDOMAIN. -/
theorem dname_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → SameHead rp rp' ∧ AG MI config held .Answer A0 s' rp') := by
  have hInv : Inv MI config held .Answer s rp := by obtain ⟨A, hA, -⟩ := hI; exact hA.toInv
  have hstep := dname_inv MI hlaw hInv d at_ len hd hdk hn h
  unfold responder.resolve.Server.dname at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hs1, hadd1⟩ := ag_add_once MI hlaw hI d hd h1
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hm1 := add_once_moves MI hlaw rp.staged.val Ls s rp d le_rfl hLs h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(res_out hr2).1, fun a l hal => absurd hal ((res_out (Q := True) hr2).2 a l)⟩
  have I1 := hadd1 (branch_cont hcf)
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
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => (I1.head _ _ _).mono (by simp [rank]), fun _ _ h => by cases h⟩
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
  obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  rename_i nm
  obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls1 hLs1 h2
  have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ h2
  have I2 := ag_staged I1 hsh2 hm2 (fun st hst => by
    obtain ⟨-, h2v, h2l⟩ := ho2 nm rfl; rw [hLs1 st hst]; omega)
  have hh2 : SameHead rp1 rp2 := by
    obtain ⟨t, -, hc⟩ := hsh2; rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨Ls2, hLs2⟩ := stageLen_of MI hlaw s2
  obtain ⟨⟨o3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hm3, ho3, -⟩ := stage_octets_moves MI hlaw s2 rp2 _ _ rp2.staged.val le_rfl Ls2 hLs2 h3
  have hsh3 := stage_octets_shape MI hlaw s2 rp2 _ _ (ag_staged_le I2) h3
  rcases o3 with _ | a3
  · simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  try simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  have I3 := ag_staged I2 hsh3 hm3 (fun st hst => by
    obtain ⟨-, h3v, h3l⟩ := ho3 a3 rfl; rw [hLs2 st hst]; omega)
  have hh3 : SameHead rp2 rp3 := by
    obtain ⟨t, -, hc⟩ := hsh3; rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e4, -, h⟩ := bind_eq_ok h
  obtain ⟨e5, -, h⟩ := bind_eq_ok h
  obtain ⟨e6, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r4, s4, rp4⟩, h4, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(res_out hr2).1, fun a l hal => absurd hal ((res_out (Q := True) hr2).2 a l)⟩
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun _ => ?_, fun _ _ impossible => by cases impossible⟩
    obtain ⟨g4, d4, L4, hb4, hf4, ho4⟩ := hstep.1 rfl
    obtain ⟨A3, ⟨-, -, L3, hb3, -, -, ha3⟩, hp3⟩ := I3
    rw [branch_cont hcf1] at h4
    obtain ⟨hpre, _⟩ := push_prefix MI hlaw hb3 _ _ h4 hb4
    rw [← ha3] at hp3
    exact ⟨L4.an, ⟨g4, d4, L4, hb4, hf4, ho4, rfl⟩, hp3.trans hpre⟩
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
    obtain ⟨⟨g4, d4, L4, hb4, hf4, ho4⟩, -⟩ := hstep.2 a l hal
    obtain ⟨A3, ⟨-, -, L3, hb3, -, -, ha3⟩, hp3⟩ := I3
    rw [branch_cont hcf1] at h4
    obtain ⟨hpre, hh4⟩ := push_prefix MI hlaw hb3 _ _ h4 hb4
    refine ⟨hs1.trans (hh2.trans (hh3.trans hh4)), L4.an, ⟨g4, d4, L4, hb4, hf4, ho4, rfl⟩, ?_⟩
    rw [← ha3] at hp3
    exact hp3.trans hpre

theorem wildOut_ag {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {z : Usize} {qtype : U16} {cname : Bool} {src m : Dns.Name} {A0 A : List Dns.RR} {aa0 : Bool}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : WildOut MI config held z qtype cname src m A aa0 r s' rp') (hp : A0 <+: A) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0) := by
  obtain ⟨hd, hn⟩ := h
  refine ⟨fun hr => ?_, fun a l hr => ?_⟩
  · obtain ⟨L', hb', ⟨g, dd, L, hb, hf, ho⟩, -, -, ⟨N, hN, -⟩, -⟩ := hd hr
    have e := built_unique hb hb'
    subst e
    exact ⟨L.an, ⟨g, dd, L, hb, hf, ho, rfl⟩, by rw [hN]; exact hp.trans (List.prefix_append _ _)⟩
  · obtain ⟨t, L', -, ⟨g, dd, L, hb, hf, ho⟩, hb', hrc, haa, ⟨N, hN, -⟩, -⟩ := hn a l hr
    have e := built_unique hb hb'
    subst e
    exact ⟨⟨L.an, ⟨g, dd, L, hb, hf, ho, rfl⟩, by rw [hN]; exact hp.trans (List.prefix_append _ _)⟩, hrc, haa⟩

theorem nxOut_ag {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {A0 A : List Dns.RR} {aa0 : Bool} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : NxOut MI config held A aa0 r s' rp') (hp : A0 <+: A) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0) :=
  ⟨fun hr => ((AG.of_ainv (h.1 hr).1).trans hp).mono (by simp [rank]), fun a l hr => absurd hr (h.2 a l)⟩

theorem absentOut_ag {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {z : Usize} {qtype : U16} {m : Dns.Name} {A0 A : List Dns.RR}
    {aa0 : Bool} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : AbsentOut MI config held s z qtype m A aa0 r s' rp') (hp : A0 <+: A) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0) := by
  rcases h with ⟨k, -, -, -, -, hw, hn⟩ | ⟨-, hn⟩
  · by_cases ho : Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · exact (hw ho).elim fun _ h => wildOut_ag h.2 hp
    · exact nxOut_ag (hn ho) hp
  · exact nxOut_ag hn hp

/-- One `one_name` call keeps the answer section at the front; going on to
another name, it keeps NOERROR, sets AA for the question's name, and stages
the next name. -/
theorem one_name_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (hrc : rp.rcode = responder.write.NOERROR) (first : Bool)
    (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa) ∧ NameIn MI s' rp' a l) := by
  have hInv : Inv MI config held .Answer s rp := by obtain ⟨A, hA, -⟩ := hI; exact hA.toInv
  have hstep := one_name_inv MI hlaw hInv at_ len hn first ask h
  have hg := hInv.good
  suffices H : (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
      (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa)) from
    ⟨H.1, fun a l hr => ⟨(H.2 a l hr).1, (H.2 a l hr).2.1, (H.2 a l hr).2.2, (hstep.2 a l hr).2⟩⟩
  have hdone : ∀ {X : Prop}, (∀ a l, r ≠ .Ok (.Next a l)) → (r = .Ok .Done → X) →
      (r = .Ok .Done → X) ∧ (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa)) :=
    fun hno hx => ⟨hx, fun a l hr => absurd hr (hno a l)⟩
  unfold responder.resolve.Server.one_name at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hdone (fun _ _ h => by cases h)
      (fun _ => (hI.head responder.write.SERVFAIL rp.aa rp.blocked).mono (by simp [rank]))
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨zone, hzone, h⟩ := bind_eq_ok h
  obtain ⟨m, hmv, hml, hmat⟩ := hn
  obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
  split at h
  · split at h
    · obtain ⟨⟨s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold responder.resolve.Server.outside at h1
      obtain ⟨st1, -, h1⟩ := bind_eq_ok h1
      obtain ⟨b1, -, h1⟩ := bind_eq_ok h1
      split at h1
      · simp only [ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact hdone (fun _ _ h => by cases h) (fun _ => (hI.head _ rp.aa true).mono (by simp [rank]))
      · simp only [ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact hdone (fun _ _ h => by cases h) (fun _ => (hI.head _ rp.aa rp.blocked).mono (by simp [rank]))
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hdone (fun _ _ h => by cases h) (fun _ => hI.mono (by simp [rank]))
  rename_i best
  have hbz := best_zone_lt MI hlaw hg st at_ _ best hzone
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  have hzl := ds_zone_lt MI best hbz _ _ z hz
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  have hn : NameIn MI s rp at_ len := ⟨m, hmv, hml, hmat⟩
  have hb1 : ∀ (b1 : Bool), AG MI config held .Answer A0 s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  have hnext : ∀ {b1 : Bool}, b1 = (first || rp.aa) → ∀ {X : Prop},
      ((r = .Ok .Done → X) ∧ (∀ a l, r = .Ok (.Next a l) → SameHead { rp with aa := b1 } rp' ∧
        AG MI config held .Answer A0 s' rp')) →
      (r = .Ok .Done → X) ∧ (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa)) := by
    intro b1 hb X ⟨h1, h2⟩
    refine ⟨h1, fun a l hr => ?_⟩
    obtain ⟨⟨e1, e2, -⟩, hag⟩ := h2 a l hr
    exact ⟨hag, by rw [e1]; exact hrc, by rw [e2, hb]⟩
  split at h
  · obtain ⟨b1, hb1e, h⟩ := bind_eq_ok h
    have e1 := aa_ite first rp.aa hb1e
    obtain ⟨b2, -, h⟩ := bind_eq_ok h
    split at h
    · exact hnext e1 (node_ag MI hlaw (hb1 b1) z at_ len hzl (hn.head rp.rcode b1 rp.blocked) h)
    · obtain ⟨b3, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_negative MI hlaw (hb1 b1) (by simp [rank]) z hzl _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hdone (fun _ _ h => by cases h) (fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hdone (res_out (Q := True) hr2).2 (res_out hr2).1
      · obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨A, hA, hp⟩ := hb1 b1
          have hrc' : ({ rp with aa := b1 } : responder.write.Reply).rcode = responder.write.NOERROR := hrc
          have hout := absent_spec MI hlaw hA hrc' z hzl at_ len m ⟨hmv, hml, hmat⟩ ask h
          obtain ⟨h1, h2⟩ := absentOut_ag hout hp
          refine ⟨h1, fun a l hr => ?_⟩
          obtain ⟨g, rc, ha⟩ := h2 a l hr
          exact ⟨g, rc, by rw [ha, e1]⟩
        · rename_i d
          obtain ⟨hj, y, hdl, -, -, hk, -⟩ := dname_above_some MI hlaw hg z st at_ m rest hmv hrest d ho1
          exact hnext e1 (dname_ag MI hlaw (hb1 b1) d at_ len hdl (fun hj' => hk)
            (hn.head rp.rcode b1 rp.blocked) h)
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨b2, hb2e, h⟩ := bind_eq_ok h
      have e2 := aa_ite first rp.aa hb2e
      exact hnext e2 (node_ag MI hlaw (hb1 b2) z at_ len hzl (hn.head rp.rcode b2 rp.blocked) h)
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨A, hA, hp⟩ := hI
      obtain ⟨-, -, -, hn1⟩ := referral_ainv MI hlaw hA (by simp [rank]) z _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hdone (fun _ _ h => by cases h) (fun _ => ⟨A, hn1 (branch_cont hcf), hp⟩)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hdone (res_out (Q := True) hr2).2 (res_out hr2).1

/-- Across a completed walk the answer section only grows. -/
theorem follows_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : Follows MI ask s rp at_ len first s' rp') :
    AG MI config held .Answer A0 s rp → NameIn MI s rp at_ len → rp.rcode = responder.write.NOERROR →
      AG MI config held .Extra A0 s' rp' := by
  induction hf with
  | done h => exact fun hI hn hrc => (one_name_ag MI hlaw hI _ _ hn hrc _ ask h).1 rfl
  | next h _ ih =>
    intro hI hn hrc
    obtain ⟨g, rc, -, hn'⟩ := (one_name_ag MI hlaw hI _ _ hn hrc _ ask h).2 _ _ rfl
    exact ih g hn' rc

/-! ## The absent-name rules at every name the walk visits -/

/-- The second conjunct of `Dns.ZoneWildcardRules` (`AbsentPart`) for the
name `n` of the zone `P`, read on the reply: its RCODE `rcode`, AA flag `aa`
and answer section `an`, for QTYPE `qtype`. -/
def AbsentRows (P : Dns.Zone × Fin (2 ^ 16) × List Dns.RR) (qtype rcode : U16) (aa : Bool)
    (an : List Dns.RR) (n : Dns.Name) : Prop :=
  ¬ P.1.NameExists P.2.1 P.2.2 n → ¬ P.1.DnameMatch P.2.1 P.2.2 n →
    ((∃ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src ∧
        (qtype.val = Dns.RRType.cname ∨ qtype.val = Dns.RRType.any ∨
          (¬ ∃ c ∈ P.2.2, c.rclass = P.2.1 ∧ Dns.Name.Equiv c.name src ∧ c.type.val = Dns.RRType.cname) ∨
          Dns.BesideCnameAnswers P.2.1 P.2.2 qtype.val src)) →
      rcode ≠ responder.write.NXDOMAIN) ∧
    (∀ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src → rcode = responder.write.NOERROR →
      ∀ a ∈ P.2.2, a.rclass = P.2.1 → Dns.Name.Equiv a.name src →
        (Dns.QuestionSelectsType qtype.val a.type.val ∨ a.type.val = Dns.RRType.cname) →
        (a.type.val = Dns.RRType.cname → ¬ Dns.BesideCnameAnswers P.2.1 P.2.2 qtype.val src) →
        ∃ x ∈ an, Dns.SameRR x { a with «name» := n }) ∧
    (∀ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src → rcode = responder.write.NOERROR →
      Dns.BesideCnameAnswers P.2.1 P.2.2 qtype.val src →
      ∀ x ∈ an, x.rclass = P.2.1 → Dns.Name.Equiv x.name n → x.type.val ≠ Dns.RRType.cname) ∧
    (∀ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src → rcode = responder.write.NXDOMAIN →
      qtype.val ≠ Dns.RRType.cname → qtype.val ≠ Dns.RRType.any →
      ∀ c ∈ P.2.2, c.rclass = P.2.1 → Dns.Name.Equiv c.name src → c.type.val = Dns.RRType.cname →
        ∃ x ∈ an, Dns.SameRR x { c with «name» := n }) ∧
    ((¬ ∃ src, Dns.WildcardSource P.1 P.2.1 P.2.2 n src) → rcode = responder.write.NXDOMAIN ∧ aa = true)

theorem noerror_ne_nxdomain : responder.write.NOERROR ≠ responder.write.NXDOMAIN := by
  unfold responder.write.NOERROR responder.write.NXDOMAIN; decide

/-- A held zone holds its origin: its SOA is there (`ZoneStructure`). -/
theorem nameExists_origin (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) {v : Dns.Name}
    (hv : Dns.Name.Equiv v (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin) :
    (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.NameExists (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 v := by
  obtain ⟨-, -, ⟨so, hso, hsn, hsc, -⟩, -⟩ := (hg.zones _ (DnsResponderStore.zoneOf_mem MI s p hp)).1
  exact ⟨so, hso, hsc, DnsResponderStore.below_of_eqv hsn,
    DnsResponderStore.below_of_eqv (DnsResponderStore.eqv_trans hsn (DnsResponderStore.eqv_symm hv))⟩

/-- `ds_zone` answers from `best`, or the name is `best`'s origin. -/
theorem ds_zone_cases (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (best : Usize) (qtype : U16) (at_ : Usize) {z : Usize}
    (h : responder.resolve.Server.ds_zone MI s best qtype at_ = ok z) :
    z = best ∨ ∃ child oc st, responder.store.Server.zone MI s best = ok child ∧
      responder.store.Server.octets MI s = ok oc ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      zones.same_name oc child.origin st at_ = ok true := by
  unfold responder.resolve.Server.ds_zone at h
  split at h
  · rw [ok.injEq] at h; exact Or.inl h.symm
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨child, hchild, h⟩ := bind_eq_ok h
    obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · rename_i hbt
      subst hbt
      exact Or.inr ⟨child, oc, st, hchild, hoc, hst, hb⟩
    · rw [ok.injEq] at h; exact Or.inl h.symm

/-- The zone `one_name` answers a name from is the held zone `p` that contains
it, unless the zone holds the name. -/
theorem zone_is_p (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (hnest : ZonesNested (dataOf MI s).zones)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (at_ : Usize) (v : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid v)
    (hx : (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = v.flat ++ rest)
    (cls qtype : U16) (p : Nat) (hp : p < (zoneRows MI s).length) (hcls : ((zoneRows MI s)[p]'hp).class = cls)
    (hc : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v)
    (hnx : ¬ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.NameExists (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.1
      (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2 v)
    {best : Option Usize} (hb : responder.store.Server.best_zone MI s st at_ cls = ok best) :
    ∃ b, best = some b ∧ b.val = p ∧
      ∀ z, responder.resolve.Server.ds_zone MI s b qtype at_ = ok z → z = b := by
  obtain ⟨b, hb', hbv⟩ := best_of_contains MI hlaw hg hnest st at_ v rest hv hx cls p hp hcls hc
  rw [hb', ok.injEq] at hb; subst hb
  refine ⟨b, rfl, hbv, fun z hz => ?_⟩
  rcases ds_zone_cases MI s b qtype at_ hz with e | ⟨child, oc, st', hchild, hoc, hst', hsame⟩
  · exact e
  exfalso
  rw [hst, ok.injEq] at hst'; subst hst'
  have hgw := hg.toW MI none
  have hbz : b.val < s.zones_len.val := by
    rw [← DnsResponderStore.zoneRows_length MI hgw]; omega
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw hgw b hbz
  rw [hzr, ok.injEq] at hchild; subst hchild
  obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
  rw [hoc', ok.injEq] at hoc; subst hoc
  have hm := origin_at MI hg b.val hzl
  have hd := DnsResponderStore.drop_of_nameAt oc' hov hm
  obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc oc' st _ at_ _ v _ rest hm.1 hv hd hx
  rw [hsame, ok.injEq] at hres; subst hres
  have heq := hiff.mp rfl
  subst hbv
  exact hnx (nameExists_origin MI hg b.val hzl (DnsResponderStore.eqv_symm heq))

theorem one_name_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hg : DnsResponderStore.StoreGood MI config s)
    (hstg : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → rp.staged.val ≤ st.length)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (first : Bool) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    Keeps MI 0 s s' ∧ rp'.qtype = rp.qtype ∧ rp'.qclass = rp.qclass := by
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hrd : RowsShort MI s := by
    intro i row hi hrec
    obtain ⟨hil, y, hrec', hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i hi
    rw [hrec, ok.injEq] at hrec'; subst hrec'
    have h16 : (2 : Nat) ^ 16 = 65536 := by norm_num
    have := hrow.rdlen
    rw [h16] at this; omega
  obtain ⟨m, hmv, hml, hmat⟩ := hn
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  have h1 := at_len (hmat st hst) (flat_pos m)
  have h2 : (wireOf (st.val.take rp.staged.val)).length ≤ st.length := by
    rw [wireOf_length, List.length_take]; simp only [Slice.length]; omega
  have hL := hLs st hst
  have hm255 : m.flat.length ≤ 255 := by rw [Dns.Wire.length_flat]; exact hmv.2
  obtain ⟨hmv', -⟩ := one_name_moves MI hlaw 0 Ls s rp at_ len first ask (Nat.zero_le _) hLs hrd
    ⟨by omega, by omega⟩ h
  exact ⟨hmv'.keeps, hmv'.qtype, hmv'.qclass⟩

/-- The names `Server::follow` answers in a walk, each at a call that is not
a CNAME loop: the first name, or one of a later call. -/
inductive Visits (MI : responder.Memory M Z R B O S X) (ask : responder.Ask) :
    responder.Server M Z R B O S X → responder.write.Reply → Usize → Usize → Bool →
      responder.Server M Z R B O S X → responder.write.Reply → Dns.Name → Prop
  | here {s rp at_ len first s' rp' v} : Follows MI ask s rp at_ len first s' rp' → NameIs MI s rp at_ len v →
      (first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false) →
      Visits MI ask s rp at_ len first s' rp' v
  | later {s rp at_ len first s1 rp1 a l s' rp' v} :
      responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s1, rp1) →
      Visits MI ask s1 rp1 a l false s' rp' v → Visits MI ask s rp at_ len first s' rp' v

theorem ag_good {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held ph A0 s rp) : DnsResponderStore.StoreGood MI config s := by
  obtain ⟨A, hA, -⟩ := h; exact hA.good

/-- The answer section a step leaves, `L1`, is at the front of the final
one. -/
theorem final_prefix (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (ask : responder.Ask)
    {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply} {a l : Usize}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {L1 L' : Secs}
    (hf : Follows MI ask s1 rp1 a l false s' rp') (hI : Inv MI config held .Answer s1 rp1)
    (hb1 : Built MI s1 rp1 L1) (hn : NameIn MI s1 rp1 a l) (hrc : rp1.rcode = responder.write.NOERROR)
    (hb' : Built MI s' rp' L') : L1.an <+: L'.an := by
  obtain ⟨g, d, L, hb, hf1, ho⟩ := hI
  have e := built_unique hb hb1
  subst e
  obtain ⟨A', ⟨-, -, L'', hb'', -, -, ha⟩, hp⟩ :=
    follows_ag MI hlaw ask hf (A0 := L.an) ⟨L.an, ⟨g, d, L, hb, hf1, ho, rfl⟩, List.prefix_refl _⟩ hn hrc
  have e2 := built_unique hb'' hb'
  subst e2
  rw [ha]; exact hp

/-- `AbsentRows` at the name `v` of one `one_name` call that is not a CNAME
loop, for the held zone `p` of the query's class that contains `v`: the
call takes the `absent` branch when `v` does not exist in `p` and is below
no DNAME there, and its wildcard or NXDOMAIN stays in the final reply. -/
theorem step_rows (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {v : Dns.Name} (hI : AG MI config held .Answer A0 s rp) (hm : NameIs MI s rp at_ len v)
    (hrc : rp.rcode = responder.write.NOERROR) (haa : first = false → rp.aa = true)
    (hnl : first = true ∨ responder.resolve.Server.followed MI s rp at_ = ok false)
    (hnc : first = true → ∀ A, AInv MI config held .Answer A s rp → ∀ x ∈ A, x.type.val ≠ Dns.RRType.cname)
    (hnest : ZonesNested (dataOf MI s).zones)
    {w : responder.resolve.Step} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (h1 : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok w, s1, rp1))
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hw : w = .Done ∨ ∃ a l, w = .Next a l)
    (hfin : w = .Done → s' = s1 ∧ rp' = rp1)
    (hcont : ∀ a l, w = .Next a l → Follows MI ask s1 rp1 a l false s' rp')
    (L' : Secs) (hb' : Built MI s' rp' L')
    (p : Nat) (hp : p < (zoneRows MI s).length) (hcls : ((zoneRows MI s)[p]'hp).class = rp.qclass)
    (hc : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v) :
    AbsentRows (zoneOf MI s p ((zoneRows MI s)[p]'hp)) rp.qtype rp'.rcode rp'.aa L'.an v := by
  intro hnx hdm
  have hg := ag_good hI
  have hgw := hg.toW MI none
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  obtain ⟨rest, hrest⟩ := drop_of_at (hm.2.2 st hst)
  have hfaa : (first || rp.aa) = true := by cases first <;> simp [haa]
  obtain ⟨hk1, -, -⟩ := one_name_keeps MI hlaw hg (ag_staged_le hI) at_ len hm.nameIn first ask h1
  have key : ∀ {best : Option Usize}, responder.store.Server.best_zone MI s st at_ rp.qclass = ok best →
      ∃ b, best = some b ∧ b.val = p ∧
        ∀ z, responder.resolve.Server.ds_zone MI s b rp.qtype at_ = ok z → z = b :=
    fun hb => zone_is_p MI hlaw hg hnest st hst at_ v rest hm.1 hrest rp.qclass rp.qtype p hp hcls hc hnx hb
  have hcase := one_name_cases MI s rp at_ len first ask h1 w rfl
  have hst_eq : ∀ {st'}, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st' → st' = st :=
    fun h => by rw [hst, ok.injEq] at h; exact h.symm
  have hoccx : ∀ (z : Usize), z.val = p → Occupied MI s z v → False := by
    intro z hzp ho
    subst hzp
    exact hnx ((occupied_iff MI hg z hp v).mp ho)
  cases hcase with
  | loop hf hb =>
    rcases hnl with h | h
    · rw [hf] at h; cases h
    · rw [h, ok.injEq] at hb; cases hb
  | @outsideFirst st' _ _ hf hst' hbz hout =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hb, -⟩ := key hbz; cases hb
  | @outsideLater st' hf hb hst' hbz =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hb, -⟩ := key hbz; cases hb
  | @referral st' best z cut _ _ _ hnl' hst' hbz hz hcut hat hnds href =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this; subst hbv
    have hzb : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    cases cut_none_of_contains MI hlaw hg _ hzb st at_ v rest hm.1 hrest hp hc hcut
  | @dsNode st' best z cut _ _ _ hnl' hst' hbz hz hcut hat hq hnode =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this; subst hbv
    have hzb : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    cases cut_none_of_contains MI hlaw hg _ hzb st at_ v rest hm.1 hrest hp hc hcut
  | @node st' best z _ _ _ hnl' hst' hbz hz hcut hex hnode =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this
    unfold responder.store.Server.exists_at at hex
    obtain ⟨o, ho, hex⟩ := bind_eq_ok hex
    cases o with
    | none => simp at hex
    | some c =>
      obtain ⟨hj, y, -, hy, hzc, -, hyv⟩ := first_at_some MI hlaw hg _ st at_ none v rest hm.1 hrest c ho
      exact (hoccx _ hbv ⟨c.val, hj, y, hy, hzc, DnsResponderStore.below_of_eqv hyv⟩).elim
  | @ent st' best z _ _ hnl' hst' hbz hz hcut hex hne hneg =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this
    exact (hoccx _ hbv ((name_exists_occ MI hlaw hgw _ st at_ v rest hm.1 hrest hne).mp rfl)).elim
  | @dname st' best z d _ _ _ hnl' hst' hbz hz hcut hex hne hda hdn =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this; subst hbv
    obtain ⟨hj, y, -, hy, hzd, hk, hbl, hne'⟩ := dname_above_some MI hlaw hg _ st at_ v rest hm.1 hrest _ hda
    have hmem : y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 :=
      (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨_, hj, by rw [hzd], hy⟩
    obtain ⟨hcl, hor⟩ := zone_rr_facts MI hg z.val hp y hmem
    have hty : y.type.val = 39 := by
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
      rw [hty, DnsResponderStore.fin16_val, hk, DnsResponderStore.DNAME_val]
    exact (hdm ⟨y, hmem, hcl, hty, hor, hbl, hne'⟩).elim
  | @absent st' best z _ _ _ hnl' hst' hbz hz hcut hex hne hda habs =>
    have e := hst_eq hst'; subst st'
    obtain ⟨b, hbe, hbv, hds⟩ := key hbz
    cases hbe
    have := hds _ hz; subst this; subst hbv
    have hzb : z.val < s.zones_len.val := by rw [← DnsResponderStore.zoneRows_length MI hgw]; exact hp
    obtain ⟨A, hA, hpA⟩ := hI
    have hA' : AInv MI config held .Answer A s { rp with aa := first || rp.aa } :=
      hA.head rp.rcode (first || rp.aa) rp.blocked
    have hout := absent_spec MI hlaw hA' hrc z hzb at_ len v hm ask habs
    have hsrc := absentOut_source MI hg z hp hc hnx hout
    -- the rows at the wildcard's name, as RRs of the zone
    have hat : ∀ (cn : Bool) (src : Dns.Name) (a : Dns.RR), a ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 →
        Dns.Name.Equiv a.name src →
        (Dns.QuestionSelectsType rp.qtype.val a.type.val ∨ (a.type.val = Dns.RRType.cname ∧ cn = true)) →
        ∃ j, AtSrc MI s1 z rp.qtype cn src j a := by
      intro cn src a ha han hsel
      obtain ⟨j, hj, hjz, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s z.val a).mp ha
      exact ⟨j, AtSrc.keeps hk1 ⟨hj, hjr, UScalar.eq_of_val_eq hjz, han, hsel⟩⟩
    have hmemsrc : ∀ (cn : Bool) (src : Dns.Name) j y, AtSrc MI s1 z rp.qtype cn src j y →
        y ∈ (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 ∧
          y.rclass = (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.1 ∧ Dns.Name.Equiv y.name src := by
      intro cn src j y hy
      obtain ⟨hj, hjr, hjz, hjn, -⟩ := AtSrc.keeps' hk1 hy
      have hmem := (DnsResponderStore.mem_zoneRRs MI s z.val y).mpr ⟨j, hj, by rw [hjz], hjr⟩
      exact ⟨hmem, (zone_rr_facts MI hg z.val hp y hmem).1, hjn⟩
    -- no CNAME of the answer so far is owned by `v` (the walk's loop check)
    have hfresh : ∀ x ∈ A, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name v := by
      intro x hx h5 hxv
      rcases hnl with hf | hfol
      · exact hnc hf A hA x hx h5
      · have := (DnsResponderLookupExact.followed_spec MI hlaw hA at_ v hm.1 hm.2.2 hfol).mpr ⟨x, hx, h5, hxv⟩
        cases this
    rcases hsrc with ⟨src, hws, cn, hcn, hwo⟩ | ⟨hnone, hnxo⟩
    · have hbes := DnsResponderLookupExact.besideAt_iff MI hg z hp rp.qtype src
      -- the wildcard's CNAME is followed exactly when no QTYPE RRset is beside it
      have hcf : Dns.BesideCnameAnswers (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.1
          (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 rp.qtype.val src → cn = false := by
        intro hB
        cases hc : cn
        · rfl
        · exact absurd (hbes.mpr hB) (hcn.mp hc)
      have hct' : ¬ Dns.BesideCnameAnswers (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.1
          (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 rp.qtype.val src → cn = true :=
        fun hnb => hcn.mpr fun hB => hnb (hbes.mp hB)
      rcases hw with rfl | ⟨a, l, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hfin rfl
        obtain ⟨L1, hb1, -, hrc1, -, hwa, hcopy, -⟩ := hwo.1 rfl
        have e := built_unique hb1 hb'
        subst e
        refine ⟨fun _ => by rw [hrc1]; exact noerror_ne_nxdomain, fun src' hws' _ a ha hac han hsel hnb => ?_,
          fun src' hws' _ hB x hx hxc hxn => ?_,
          fun src' hws' hnx' => absurd (hrc1 ▸ hnx') noerror_ne_nxdomain, fun hno => absurd ⟨src, hws⟩ hno⟩
        · rw [wildcardSource_unique hws' hws] at han hnb
          obtain ⟨j, hj⟩ := hat cn src a ha han (by
            rcases hsel with hs | hs
            · exact Or.inl hs
            · exact Or.inr ⟨hs, hct' (hnb hs)⟩)
          exact hcopy j a hj
        · rw [wildcardSource_unique hws' hws] at hB
          have hf := hcf hB
          obtain ⟨N, hN, hNs⟩ := hwa
          rw [hN] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact fun h5 => hfresh x hx h5 hxn
          · obtain ⟨j, y, hy, rfl⟩ := hNs x hx
            obtain ⟨-, -, -, -, hsel⟩ := hy
            rcases hsel with hs | ⟨-, hc⟩
            · intro h5
              have e := DnsResponderLookupNegative.beside_selects hB.1 hs
              have h5' : y.type.val = Dns.RRType.cname := h5
              rw [e] at h5'
              exact (DnsResponderLookupNegative.beside_ne hB.1).1 h5'
            · rw [hf] at hc; cases hc
      · obtain ⟨t, L1, hn1, hI1, hb1, hrc1, -, -, hcopy, hq5, hq255, j0, y0, hat0, hy05, -⟩ := hwo.2 a l rfl
        have hpre := final_prefix MI hlaw ask (hcont a l rfl) hI1 hb1 hn1.nameIn hrc1 hb'
        have hcopy' : ∀ j y, AtSrc MI s1 z rp.qtype cn src j y → ∃ x ∈ L'.an, Dns.SameRR x { y with «name» := v } :=
          fun j y hy => by
            obtain ⟨x, hx, hxs⟩ := hcopy j y hy
            exact ⟨x, hpre.subset hx, hxs⟩
        -- the CNAME followed: the switch is on, so no QTYPE RRset is beside it
        have hnb : ¬ Dns.BesideCnameAnswers (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.1
            (zoneOf MI s z.val ((zoneRows MI s)[z.val]'hp)).2.2 rp.qtype.val src := by
          intro hB
          have hf := hcf hB
          obtain ⟨-, -, -, -, hsel⟩ := hat0
          rcases hsel with hs | ⟨-, hc⟩
          · have e := DnsResponderLookupNegative.beside_selects hB.1 hs
            have h5' : y0.type.val = Dns.RRType.cname := hy05
            rw [e] at h5'
            exact (DnsResponderLookupNegative.beside_ne hB.1).1 h5'
          · rw [hf] at hc; cases hc
        refine ⟨fun ⟨src', hws', hor⟩ => ?_, fun src' hws' _ a ha hac han hsel _ => ?_,
          fun src' hws' _ hB => ?_,
          fun src' hws' _ _ _ c hcm hcc hcn hct => ?_, fun hno => absurd ⟨src, hws⟩ hno⟩
        · rw [wildcardSource_unique hws' hws] at hor
          rcases hor with h5 | h255 | hnoc | hB
          · exact absurd h5 hq5
          · exact absurd h255 hq255
          · obtain ⟨hmem, hcl, hyn⟩ := hmemsrc cn src j0 y0 hat0
            exact absurd ⟨y0, hmem, hcl, hyn, hy05⟩ hnoc
          · exact absurd hB hnb
        · rw [wildcardSource_unique hws' hws] at han
          obtain ⟨j, hj⟩ := hat cn src a ha han (by
            rcases hsel with hs | hs
            · exact Or.inl hs
            · exact Or.inr ⟨hs, hct' hnb⟩)
          exact hcopy' j a hj
        · rw [wildcardSource_unique hws' hws] at hB
          exact absurd hB hnb
        · rw [wildcardSource_unique hws' hws] at hcn
          obtain ⟨j, hj⟩ := hat cn src c hcm hcn (Or.inr ⟨hct, hct' hnb⟩)
          exact hcopy' j c hj
    · rcases hw with rfl | ⟨a, l, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hfin rfl
        obtain ⟨-, hrc1, haa1⟩ := hnxo.1 rfl
        refine ⟨fun ⟨src, hws, _⟩ => absurd ⟨src, hws⟩ hnone, fun src hws => absurd ⟨src, hws⟩ hnone,
          fun src hws => absurd ⟨src, hws⟩ hnone,
          fun src hws => absurd ⟨src, hws⟩ hnone, fun _ => ⟨hrc1, by rw [haa1]; exact hfaa⟩⟩
      · exact absurd rfl (hnxo.2 a l)

/-- `AbsentRows` at every name a completed walk visits (not as a CNAME
loop), in the final reply, for the held zone of the query's class that
contains it. -/
theorem visit_rows (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {v : Dns.Name}
    (hv : Visits MI ask s rp at_ len first s' rp' v) :
    ∀ (A0 : List Dns.RR), AG MI config held .Answer A0 s rp → NameIn MI s rp at_ len →
      rp.rcode = responder.write.NOERROR → (first = false → rp.aa = true) →
      (first = true → ∀ A, AInv MI config held .Answer A s rp → ∀ x ∈ A, x.type.val ≠ Dns.RRType.cname) →
      ∀ L', Built MI s' rp' L' →
      ∀ p (hp : p < (zoneRows MI s).length), ((zoneRows MI s)[p]'hp).class = rp.qclass →
        (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains v →
        AbsentRows (zoneOf MI s p ((zoneRows MI s)[p]'hp)) rp.qtype rp'.rcode rp'.aa L'.an v := by
  induction hv with
  | here hf hm hnl =>
    intro A0 hI hn hrc haa hnc L' hb' p hp hcls hc
    have hnest : ZonesNested (dataOf MI _).zones := DnsResponderStore.StoreGood.zonesNested MI (ag_good hI)
    cases hf with
    | done h1 =>
      exact step_rows MI hlaw ask hI hm hrc haa hnl hnc hnest h1 (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩)
        (fun a l h => by cases h) L' hb' p hp hcls hc
    | next h1 hf' =>
      exact step_rows MI hlaw ask hI hm hrc haa hnl hnc hnest h1 (Or.inr ⟨_, _, rfl⟩) (fun h => by cases h)
        (fun a l h => by cases h; exact hf') L' hb' p hp hcls hc
  | later h1 hv' ih =>
    intro A0 hI hn hrc haa hnc L' hb' p hp hcls hc
    rename_i s0 rp0 at0 len0 first0 s1 rp1 a l s'' rp'' v0
    obtain ⟨g1, rc1, aa1, hn1⟩ := (one_name_ag MI hlaw hI _ _ hn hrc _ ask h1).2 _ _ rfl
    obtain ⟨hk, hqt, hqc⟩ := one_name_keeps MI hlaw (ag_good hI) (ag_staged_le hI) _ _ hn _ ask h1
    have haa1 : rp1.aa = true := by rw [aa1]; cases first0 <;> simp [haa]
    obtain ⟨t, t2, rfl, -, -⟩ := hk
    have := ih A0 g1 hn1 rc1 (fun _ => haa1) (fun h => by cases h) L' hb' p hp (by rw [hqc]; exact hcls) hc
    rw [hqt] at this
    exact this

/-! ## The SOA a negative answer carries, against the zone's SOAs -/

theorem sameRR_symm' {a b : Dns.RR} (h : Dns.SameRR a b) : Dns.SameRR b a := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  exact ⟨⟨DnsResponderStore.eqv_symm h1, h2.symm, h3.symm, h4.symm, fun h30 => (h5 (h3 ▸ h30)).symm⟩, h6.symm⟩

theorem sameRR_trans' {a b c : Dns.RR} (h1 : Dns.SameRR a b) (h2 : Dns.SameRR b c) : Dns.SameRR a c := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := h1
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6⟩ := h2
  exact ⟨⟨DnsResponderStore.eqv_trans a1 b1, a2.trans b2, a3.trans b3, a4.trans b4,
    fun h30 => (a5 h30).trans (b5 (a3 ▸ h30))⟩, a6.trans b6⟩

theorem sameRR_ttl (y : Dns.RR) (t : Fin (2 ^ 32)) : Dns.SameRR y { y with ttlRaw := t } :=
  ⟨⟨DnsResponderStore.eqv_refl _, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

/-- A held zone's apex is in the zone: its cuts are strictly below it. -/
theorem contains_apex (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) {n : Dns.Name}
    (hn : Dns.Name.Equiv n (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin) :
    (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains n := by
  obtain ⟨-, -, -, hcuts, -⟩ := (hg.zones _ (DnsResponderStore.zoneOf_mem MI s p hp)).1
  refine ⟨DnsResponderStore.below_of_eqv hn, fun c hc hb => ?_⟩
  obtain ⟨-, hco, hne, -⟩ := hcuts c hc
  have h1 : Dns.Name.AtOrBelow (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin c :=
    DnsResponderStore.below_congr hn (DnsResponderStore.eqv_refl _) hb
  have hco' : Dns.Name.canon (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin <:+ Dns.Name.canon c := hco
  have h1' : Dns.Name.canon c <:+ Dns.Name.canon (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin := h1
  exact hne (List.IsSuffix.eq_of_length h1' (le_antisymm h1'.length_le hco'.length_le))

/-- The RR of a held zone's SOA row is owned by the zone's origin. -/
theorem soa_name (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (z : Nat)
    (hzl : z < (zoneRows MI s).length)
    (hsl : ((zoneRows MI s)[z]'hzl).soa.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[((zoneRows MI s)[z]'hzl).soa.val]'hsl) = some y) :
    y.name = (zoneOf MI s z ((zoneRows MI s)[z]'hzl)).1.origin := by
  obtain ⟨rs, hrs, -, -, hown, hownl⟩ := (hg.zoneRowsOk z hzl).soa
  have hrs' : (recordRows MI s)[((zoneRows MI s)[z]'hzl).soa.val]'hsl = rs :=
    Option.some.inj ((List.getElem?_eq_getElem hsl).symm.trans hrs)
  obtain ⟨y', hy'⟩ := hg.rows _ (List.getElem_mem hsl)
  have e : y' = y := by rw [hy'.rr] at hy; exact Option.some.inj hy
  subst e
  have h1 := hy'.owner
  rw [hrs', hown, hownl] at h1
  have h2 := origin_at MI hg z hzl
  have := (DnsResponderStore.nameAt_of h1).symm.trans (DnsResponderStore.nameAt_of h2)
  exact Option.some.inj this

/-- The SOA `negative_soa` sends, `sent`, against every SOA of the zone at
its origin, `source`: `source` has the SOA's fields with the same MINIMUM,
`sent` is the same RR (one SOA per zone, `ZoneStructure`), and its TTL is
the lesser of `source`'s TTL (one per RRSet, RFC 2181 5.2) and the clamped
MINIMUM: the conclusion of `Dns.NegativeSoaTtl` (RFC 2308 3). -/
theorem soa_sent (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) (p : Nat)
    (hp : p < (zoneRows MI s).length) {y : Dns.RR}
    (hy : y ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2) (hyt : y.type.val = Dns.RRType.soa)
    (hyn : Dns.Name.Equiv y.name (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin)
    {mn rn : Dns.Name} {ser rf rt ex mi : Fin (2 ^ 32)} (hyr : y.rdata = .soa mn rn ser rf rt ex mi)
    {sent : Dns.RR} (hsent : sent = { y with ttlRaw := sent.ttlRaw })
    (httl : sent.ttlRaw.val = min y.ttl (Dns.ttlClamp mi.val)) :
    ∀ source ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2, source.type.val = Dns.RRType.soa →
      Dns.Name.Equiv source.name (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.origin →
      ∃ mn' rn' ser' rf' rt' ex' mi', source.rdata = .soa mn' rn' ser' rf' rt' ex' mi' ∧
        Dns.SameRR source sent ∧ sent.ttlRaw.val = min source.ttl (Dns.ttlClamp mi'.val) := by
  intro source hs hst hsn
  obtain ⟨-, -, ⟨s0, hs0, -, -, -, huniq⟩, -⟩ := (hg.zones _ (DnsResponderStore.zoneOf_mem MI s p hp)).1
  have hfy := zone_rr_facts MI hg p hp y hy
  have hfs := zone_rr_facts MI hg p hp source hs
  have h0s := huniq source hs (contains_apex MI hg p hp hsn) hfs.1 hst
  have h0y := huniq y hy (contains_apex MI hg p hp hyn) hfy.1 hyt
  have hsy : Dns.SameRR source y := sameRR_trans' (sameRR_symm' h0s) h0y
  have hcanon := hsy.2
  rw [hyr] at hcanon
  obtain ⟨mn', rn', ser', rf', rt', ex', mi', hsr, hmi⟩ : ∃ mn' rn' ser' rf' rt' ex' mi',
      source.rdata = .soa mn' rn' ser' rf' rt' ex' mi' ∧ mi' = mi := by
    cases hr : source.rdata <;> rw [hr] at hcanon <;> simp [Dns.RData.canon] at hcanon
    case soa mn' rn' ser' rf' rt' ex' mi' => exact ⟨mn', rn', ser', rf', rt', ex', mi', rfl, hcanon.2.2.2.2.2.2⟩
  have held : ∀ x ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2, x ∈ (dataOf MI s).held := by
    intro x hx
    obtain ⟨j, hj, -, hjr⟩ := (DnsResponderStore.mem_zoneRRs MI s p x).mp hx
    exact held_of_row MI s j hj hjr
  have httl' : y.ttlRaw = source.ttlRaw := hg.ttls y (held y hy) source (held source hs) (sameRR_symm' hsy).1
  refine ⟨mn', rn', ser', rf', rt', ex', mi', hsr, ?_, ?_⟩
  · rw [hsent]; exact sameRR_trans' hsy (sameRR_ttl y _)
  · rw [httl, hmi]
    unfold Dns.RR.ttl
    rw [httl']

end DnsResponderLookupAbsent

#print axioms DnsResponderLookupAbsent.closest_spec
#print axioms DnsResponderLookupAbsent.absent_loop_spec
#print axioms DnsResponderLookupAbsent.absent_spec
#print axioms DnsResponderLookupAbsent.absentOut_source
#print axioms DnsResponderLookupAbsent.negative_soa
#print axioms DnsResponderLookupAbsent.node_ag
#print axioms DnsResponderLookupAbsent.dname_ag
#print axioms DnsResponderLookupAbsent.one_name_ag
#print axioms DnsResponderLookupAbsent.follows_ag
#print axioms DnsResponderLookupAbsent.step_rows
#print axioms DnsResponderLookupAbsent.visit_rows
#print axioms DnsResponderLookupAbsent.soa_sent

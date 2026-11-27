import DnsResponderLookupNegative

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
    (z : Usize) (qtype : U16) (src m : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool)
    (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (r = .Ok .Done → ∃ L', Built MI s' rp' L' ∧ Inv MI config held .Extra s' rp' ∧
    rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0 ∧ WildAn MI s' z qtype src m A0 L'.an ∧
    (∀ j y, AtSrc MI s' z qtype src j y → ∃ x ∈ L'.an, Dns.SameRR x { y with «name» := m }) ∧
    (qtype.val ≠ 5 → qtype.val ≠ 255 → ∀ j y, AtSrc MI s' z qtype src j y → y.type.val ≠ 5)) ∧
  (∀ a l, r = .Ok (.Next a l) → ∃ t L', NameIs MI s' rp' a l t ∧ Inv MI config held .Answer s' rp' ∧
    Built MI s' rp' L' ∧ rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0 ∧
    WildAn MI s' z qtype src m A0 L'.an ∧
    (∀ j y, AtSrc MI s' z qtype src j y → ∃ x ∈ L'.an, Dns.SameRR x { y with «name» := m }) ∧
    qtype.val ≠ 5 ∧ qtype.val ≠ 255 ∧
    ∃ j y, AtSrc MI s' z qtype src j y ∧ y.type.val = 5 ∧ y.rdata = .cname t)

/-- What `nxdomain` gives when it completes the answer (the conclusion of
`nxdomain_spec`): the answer section `A` kept, NXDOMAIN, AA kept; it never
goes on to another name. -/
def NxOut (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (A : List Dns.RR) (aa0 : Bool) (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (r = .Ok .Done → AInv MI config held .Authority A s' rp' ∧ rp'.rcode = responder.write.NXDOMAIN ∧
    rp'.aa = aa0) ∧ (∀ a l, r ≠ .Ok (.Next a l))

theorem wildOut_err (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (z : Usize) (qtype : U16) (src m : Dns.Name) (A0 : List Dns.RR) (aa0 : Bool) (e : responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    WildOut MI config held z qtype src m A0 aa0 (.Err e) s' rp' :=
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
      WildOut MI config held z rp.qtype (Dns.wildcardLabel :: m.drop k) m A rp.aa r s' rp') ∧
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
    exact ⟨fun _ => wildOut_err .., fun _ => nxOut_err ..⟩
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
    exact ⟨fun _ => wildOut_err .., fun _ => nxOut_err ..⟩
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
    exact wildcard_loop_spec MI hlaw z at_ len rp.staged rp.qtype m src A rp.aa _ _ _ none 0#i32 0#usize
      r s' rp' L le_rfl I2.toInv hbL hz hrc rfl hm2n (fun st' h' => by
        rw [hst2, ok.injEq] at h'; subst h'; exact hstar) hsv ⟨[], by rw [haL]; simp, by simp⟩
      (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun _ j hj => absurd hj (Nat.not_lt_zero _))
      (by simp) (fun a l h => by cases h) (fun _ _ _ j hj => absurd hj (Nat.not_lt_zero _)) h
  · rename_i hbf
    have hno : ¬ Occupied MI s z src := fun ho => hbf (hocc.mpr ho)
    refine ⟨fun ho => absurd ho hno, fun _ => ?_⟩
    have I3 : AInv MI config held .Answer A { s with arenas := { s.arenas with stage := t2 } } rp :=
      ainv_staged hI ⟨t2, rfl, Or.inl ⟨rfl, rfl⟩⟩ ⟨hm12.keeps, le_rfl, rfl, rfl, rfl, rfl, rfl⟩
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
      WildOut MI config held z qtype (Dns.wildcardLabel :: m.drop k) m A aa0 r s' rp') ∧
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
      WildOut MI config held z qtype src m A aa0 r s' rp') ∨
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

end DnsResponderLookupAbsent

#print axioms DnsResponderLookupAbsent.closest_spec
#print axioms DnsResponderLookupAbsent.absent_loop_spec
#print axioms DnsResponderLookupAbsent.absent_spec
#print axioms DnsResponderLookupAbsent.absentOut_source

import DnsEngine.Lemmas.Responder.Lookup.AnswerNoDupBase
import DnsEngine.Lemmas.Responder.Lookup.NoDup
import DnsEngine.Lemmas.Responder.Lookup.ClassInv

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupNoDup (ND nd_snoc nodup_rows)
open DnsResponderLookupNegative (AInv NameIs AtSrc)

namespace DnsResponderLookupAnswerNoDup
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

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

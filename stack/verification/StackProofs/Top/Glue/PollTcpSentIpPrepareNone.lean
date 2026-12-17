import StackProofs.Top.Glue.PollTcpSentIpWrapFields

/-! Unconditional transfer of raw `(ipLayer R MB).prepare ip tick = ok (none, ip)`
across `(ipLayer R MB).wrap`, including `Ip.expire` no-op inversion without
extra reassembly invariants. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-! ## Section 3: Unconditional transfer of raw `Ip.prepare = ok (none, ·)` across `Ip.wrap` -/

private theorem reasm_free_slots {r r' : reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize)
    (Array Cidr6 4#usize) (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)} {at_ : Usize}
    (hfree : reasm.Reassembly.free (ipMem R MB) r at_ = ok r') :
    (∃ sl', r'.slots.val[at_.val]? = some sl' ∧ sl'.phase = .Free) ∧
    (∀ j, j ≠ at_.val → r'.slots.val[j]? = r.slots.val[j]?) := by
  unfold reasm.Reassembly.free at hfree
  obtain ⟨_, _, hfree⟩ := Library.bind_ok_inv hfree
  obtain ⟨_, _, hfree⟩ := Library.bind_ok_inv hfree
  obtain ⟨_, _, hfree⟩ := Library.bind_ok_inv hfree
  obtain ⟨⟨s2, back2⟩, hasmut, hfree⟩ := Library.bind_ok_inv hfree
  simp only [uncurry_apply_pair] at hfree
  obtain ⟨⟨s3, back3⟩, hidx, hfree⟩ := Library.bind_ok_inv hfree
  simp only [uncurry_apply_pair] at hfree
  unfold reasm.Reassembly.recount at hfree
  obtain ⟨_, _, hfree⟩ := Library.bind_ok_inv hfree
  obtain ⟨_, _, hfree⟩ := Library.bind_ok_inv hfree
  cases Library.ok_inj hfree
  unfold Slice.index_mut_usize at hidx
  obtain ⟨x, hx, hidx⟩ := Library.bind_ok_inv hidx
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hidx
  have hget : s2.val[at_.val]? = some x := by
    unfold Slice.index_usize at hx
    rw [Slice.getElem?_Usize_eq] at hx
    cases h : s2.val[at_.val]? with
    | none => simp [h] at hx
    | some v => simp [h] at hx; rw [hx]
  have hlt : at_.val < s2.val.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  obtain ⟨⟨places, back⟩, mutable, vals, _, written⟩ :=
    Library.ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec r.slots)
  have hnative : (ipMem R MB).coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r.slots =
      ok (places, back) := mutable
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hasmut.symm.trans hnative)
  have hrowVals : (s2.set at_ { x with phase := .Free }).val =
      r.slots.val.set at_.val { x with phase := .Free } := by
    simp only [Slice.set, Slice.setAtNat, Slice.from_val, vals]
  have hrowLen : (s2.set at_ { x with phase := .Free }).length = (4#usize).val := by
    simp [Slice.length, hrowVals]
  have hval : (back2 (s2.set at_ { x with phase := .Free })).val =
      r.slots.val.set at_.val { x with phase := .Free } :=
    (written _ hrowLen).trans hrowVals
  have hltArr : at_.val < r.slots.val.length := by rw [← vals]; exact hlt
  refine ⟨⟨{ x with phase := .Free }, ?_, rfl⟩, ?_⟩
  · change (back2 (s2.set at_ { x with phase := .Free })).val[at_.val]? = _
    rw [hval, List.getElem?_set_self hltArr]
  · intro j hne
    change (back2 (s2.set at_ { x with phase := .Free })).val[j]? = _
    rw [hval, List.getElem?_set_ne hne.symm]

private theorem expire_loop_never_unfrees {now : U64} :
    ∀ (s : StackDriven.IpState R MB) (at_ : Usize) (res : _),
      Ip.expire_loop (ipMem R MB) s now at_ = ok res →
      ∀ (j : Nat) (sl : reasm.Slot), s.reasm.slots.val[j]? = some sl → sl.phase = .Free →
        ∃ sl' : reasm.Slot, res.2.2.1.val[j]? = some sl' ∧ sl'.phase = .Free := by
  apply Ip.expire_loop.fixpoint_induct (ipMem R MB) now
    (motive := fun loop => ∀ s at_ res, loop s at_ = ok res →
      ∀ (j : Nat) (sl : reasm.Slot), s.reasm.slots.val[j]? = some sl → sl.phase = .Free →
        ∃ sl' : reasm.Slot, res.2.2.1.val[j]? = some sl' ∧ sl'.phase = .Free)
  · intro chain hchain s at_ res hrun j sl hsl hph
    exact Loop.answers_admissible2 (fun s at_ res =>
      ∀ (j : Nat) (sl : reasm.Slot), s.reasm.slots.val[j]? = some sl → sl.phase = .Free →
        ∃ sl' : reasm.Slot, res.2.2.1.val[j]? = some sl' ∧ sl'.phase = .Free)
      chain hchain s at_ res hrun j sl hsl hph
  · intro loop ih s at_ res hrun j sl hsl hph
    dsimp only at hrun
    split at hrun
    · obtain ⟨b, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
      have hs1Free : ∃ sl1, s1.reasm.slots.val[j]? = some sl1 ∧ sl1.phase = .Free := by
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1; subst hs1; exact ⟨sl, hsl, hph⟩
        | true =>
          simp only [↓reduceIte] at hs1
          unfold Ip.end_slot at hs1
          obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
          obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
          obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
          obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
          obtain ⟨r', hr', hs1⟩ := Library.bind_ok_inv hs1
          cases Library.ok_inj hs1
          obtain ⟨hAt, hNe⟩ := reasm_free_slots hr'
          by_cases hja : j = at_.val
          · subst hja; exact hAt
          · rw [hNe j hja]; exact ⟨sl, hsl, hph⟩
      obtain ⟨sl1, hsl1, hph1⟩ := hs1Free
      exact ih s1 at1 res hrun j sl1 hsl1 hph1
    · cases Library.ok_inj hrun; exact ⟨sl, hsl, hph⟩

private theorem expire_loop_eq_slots_noop {now : U64} :
    ∀ (m : Nat) (s : StackDriven.IpState R MB) (at_ : Usize) (res : _),
      s.reasm.count.val - at_.val ≤ m →
      Ip.expire_loop (ipMem R MB) s now at_ = ok res →
      res.2.2.1 = s.reasm.slots →
      res.1 = s.host ∧
      ∀ h', Ip.expire_loop (ipMem R MB) { s with host := h' } now at_ = ok (h', res.2) := by
  intro m
  induction m with
  | zero =>
    intro s at_ res hm hrun _
    have hge : ¬ (at_ < s.reasm.count) := by
      intro hlt; have : at_.val < s.reasm.count.val := hlt; omega
    rw [Ip.expire_loop] at hrun
    simp only [hge, ↓reduceIte, ok.injEq] at hrun
    subst hrun
    refine ⟨rfl, fun h' => ?_⟩
    rw [Ip.expire_loop]; simp only [hge, ↓reduceIte]
  | succ k ih =>
    intro s at_ res hm hrun hslots
    rw [Ip.expire_loop] at hrun
    by_cases hlt : at_ < s.reasm.count
    · simp only [hlt, ↓reduceIte] at hrun
      obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1; subst hs1
        have hat1v : at1.val = at_.val + 1 := by
          have := Library.add_val hat1; have h1v : (1#usize).val = 1 := rfl; omega
        have hltv : at_.val < s.reasm.count.val := hlt
        obtain ⟨hh, htr⟩ := ih s at1 res (by omega) hrun hslots
        refine ⟨hh, fun h' => ?_⟩
        rw [Ip.expire_loop]
        simp only [hlt, ↓reduceIte]
        rw [hb, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hat1]
        exact htr h'
      | true =>
        exfalso
        simp only [↓reduceIte] at hs1
        have hNotFree : ∃ sl, s.reasm.slots.val[at_.val]? = some sl ∧ sl.phase ≠ .Free := by
          unfold reasm.Reassembly.expired at hb
          obtain ⟨ss, hss, hb⟩ := Library.bind_ok_inv hb
          obtain ⟨slot, hsl, hb⟩ := Library.bind_ok_inv hb
          obtain ⟨used, hused, hb⟩ := Library.bind_ok_inv hb
          have husedT : used = true := by
            cases used with
            | true => rfl
            | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hb
          subst husedT
          have hne : slot.phase ≠ .Free := by
            cases hp : slot.phase <;> simp [hp] at hused <;> (intro h; cases h)
          have hget : ss.val[at_.val]? = some slot := by
            unfold Slice.index_usize at hsl
            rw [Slice.getElem?_Usize_eq] at hsl
            cases h : ss.val[at_.val]? with
            | none => simp [h] at hsl
            | some v => simp [h] at hsl; rw [hsl]
          have href : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots =
              ok s.reasm.slots.to_slice := rfl
          cases Library.ok_inj (hss.symm.trans href)
          exact ⟨slot, by simpa [Array.val_to_slice] using hget, hne⟩
        unfold Ip.end_slot at hs1
        obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
        obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
        obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
        obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
        obtain ⟨r', hr', hs1⟩ := Library.bind_ok_inv hs1
        cases Library.ok_inj hs1
        obtain ⟨⟨sl1, hsl1, hph1⟩, _⟩ := reasm_free_slots hr'
        obtain ⟨sl2, hsl2, hph2⟩ := expire_loop_never_unfrees { s with host := _, reasm := r' } at1 res hrun at_.val sl1 hsl1 hph1
        rw [hslots] at hsl2
        obtain ⟨sl0, hsl0, hne0⟩ := hNotFree
        cases Option.some.inj (hsl0.symm.trans hsl2)
        exact hne0 hph2
    · simp only [hlt, ↓reduceIte, ok.injEq] at hrun
      subst hrun
      refine ⟨rfl, fun h' => ?_⟩
      rw [Ip.expire_loop]; simp only [hlt, ↓reduceIte]

private theorem ip_expire_eq_self {ip : StackDriven.IpState R MB} {h2 : _} {eff : U64}
    (hexp : Ip.expire (ipMem R MB) { ip with host := h2 } eff = ok ip) :
    h2 = ip.host ∧
    ∀ h', Ip.expire (ipMem R MB) { ip with host := h' } eff = ok { ip with host := h' } := by
  unfold Ip.expire at hexp
  rw [Machines.call_time_eq, bind_ok] at hexp
  obtain ⟨res, hloop, hexp⟩ := Library.bind_ok_inv hexp
  have heq := Library.ok_inj hexp
  have hslots : res.2.2.1 = ip.reasm.slots := congrArg (fun x => x.reasm.slots) heq
  obtain ⟨hh, htr⟩ := expire_loop_eq_slots_noop ip.reasm.count.val { ip with host := h2 } 0#usize res
    (by simp) hloop hslots
  have h2Eq : h2 = ip.host := hh.symm.trans (congrArg Ip.host heq)
  refine ⟨h2Eq, fun h' => ?_⟩
  unfold Ip.expire
  rw [Machines.call_time_eq, bind_ok, htr h', bind_ok]
  rcases res with ⟨rh, rm, rs, rc, rdm, rhld, rear, rdef, rret, rfv6⟩
  have h1 : ip.reasm = {
      memory := rm, slots := rs, count := rc, data_max := rdm,
      holding := rhld, earliest := rear
    } := (congrArg Ip.reasm heq).symm
  have hdef : ip.deferred_at = rdef := (congrArg Ip.deferred_at heq).symm
  have hret : ip.retry = rret := (congrArg Ip.retry heq).symm
  have hfv6 : ip.failed_v6 = rfv6 := (congrArg Ip.failed_v6 heq).symm
  cases ip; simp only at h1 hdef hret hfv6; subst h1 hdef hret hfv6; rfl

private theorem host_tick_monotone {h h' : IpWrapStackHost R MB} {now res : U64}
    (ht : Host.tick (ipMem R MB) h now = ok (res, h')) :
    h' = { h with now := h'.now } ∧ h.now.val ≤ h'.now.val := by
  unfold Host.tick at ht
  rw [Machines.call_time_eq, bind_ok] at ht
  split at ht
  · rename_i hgt
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj ht
    have : h.now.val < (Machines.callNow now).val := hgt
    exact ⟨rfl, by dsimp only; omega⟩
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ht
    exact ⟨rfl, le_refl _⟩

private theorem host_path_mtu_clock_monotone {h h' : IpWrapStackHost R MB} {now : U64}
    (hp : Host.path_mtu_clock (ipMem R MB) h now = ok h') :
    h' = { h with now := h'.now } ∧ h.now.val ≤ h'.now.val := by
  unfold Host.path_mtu_clock at hp
  split at hp
  · obtain ⟨⟨_, h1⟩, ht, hp⟩ := Library.bind_ok_inv hp
    cases Library.ok_inj hp; exact host_tick_monotone ht
  · cases Library.ok_inj hp; exact ⟨rfl, le_refl _⟩

private theorem host_settle_owed_monotone {h h' : IpWrapStackHost R MB} {now : U64}
    (hs : Host.settle_owed (ipMem R MB) h now = ok h') :
    h' = { h with icmp := h'.icmp, path_mtu_entries := h'.path_mtu_entries, now := h'.now } ∧
    h.now.val ≤ h'.now.val := by
  unfold Host.settle_owed at hs
  obtain ⟨⟨_, _⟩, _, hs⟩ := Library.bind_ok_inv hs; simp only [uncurry_apply_pair] at hs
  obtain ⟨_, _, hs⟩ := Library.bind_ok_inv hs
  obtain ⟨_, _, hs⟩ := Library.bind_ok_inv hs
  simp only [lift, bind_ok] at hs
  obtain ⟨⟨_, _⟩, _, hs⟩ := Library.bind_ok_inv hs; simp only [uncurry_apply_pair] at hs
  split at hs
  · obtain ⟨⟨_, h1⟩, ht, hs⟩ := Library.bind_ok_inv hs
    cases Library.ok_inj hs
    obtain ⟨heq, hle⟩ := host_tick_monotone ht
    rw [heq]; exact ⟨rfl, hle⟩
  · cases Library.ok_inj hs; exact ⟨rfl, le_refl _⟩

/-- `Ip.wrap` preserves raw `(ipLayer R MB).prepare ip tick = ok (none, ip)`
unconditionally across all address families, DF modes, installed static routes,
deferred/retry-waiting ICMP heads, PMTU4/6, and reassembly tables. -/
theorem ip_wrap_keeps_prepare_none {ip ip' : StackDriven.IpState R MB} {tick : U64}
    {req : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (hprep : (ipLayer R MB).prepare ip tick = ok (none, ip))
    (hwrap : (ipLayer R MB).wrap ip tick req out = ok (ip', out')) :
    (ipLayer R MB).prepare ip' tick = ok (none, ip') := by
  have f := ip_wrap_fields_preserved hwrap
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) ip tick = ok (none, ip) at hprep
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at hprep
  rw [Machines.call_time_eq, bind_ok] at hprep
  set now1 := Machines.callNow tick with hnow1_def
  obtain ⟨iw, hiw, hprep⟩ := Library.bind_ok_inv hprep
  simp only [lift, bind_ok] at hprep
  obtain ⟨hr, hhr, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨hid, hhid, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨h1, hh1, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨h2, hh2, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨self1, hself1, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨o, ho, hprep⟩ := Library.bind_ok_inv hprep
  have hself1Eq : self1 = ip := by
    cases o with
    | none => exact (Library.ok_pair_inj hprep).2
    | some _ =>
      cases hret : self1.retry with
      | none =>
        simp only [hret] at hprep
        split at hprep
        · exact (Library.ok_pair_inj hprep).2
        · cases (Library.ok_pair_inj hprep).1
      | some p =>
        simp only [hret] at hprep
        obtain ⟨hop, retry⟩ := p
        obtain ⟨b3, _, hprep⟩ := Library.bind_ok_inv hprep
        cases b3 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hprep
          obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
          cases (Library.ok_pair_inj hprep).1
        | true =>
          simp only [↓reduceIte] at hprep
          cases retry with
          | OnLowerProgress => exact (Library.ok_pair_inj hprep).2
          | At due =>
            by_cases hge : core.cmp.impls.OrdU64.max now1 self1.host.now ≥ due
            · simp only [hge, ↓reduceIte] at hprep
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
              cases (Library.ok_pair_inj hprep).1
            · simp only [hge, ↓reduceIte] at hprep
              exact (Library.ok_pair_inj hprep).2
  subst self1
  have h2AndReasm : h2 = ip.host ∧
      ∀ (h' : IpWrapStackHost R MB),
        core.cmp.impls.OrdU64.max now1 h'.now = core.cmp.impls.OrdU64.max now1 ip.host.now →
        (if ip.reasm.earliest != core.num.U64.MAX then do
          let eff ← if now1 > h'.now then ok now1 else ok h'.now
          let i20 ← reasm.Reassembly.wake (ipMem R MB) ip.reasm
          if i20 ≤ eff then Ip.expire (ipMem R MB) { ip with host := h' } eff else ok { ip with host := h' }
        else ok { ip with host := h' }) = ok { ip with host := h' } := by
    by_cases hear : ip.reasm.earliest = core.num.U64.MAX
    · simp only [hear, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hself1
      refine ⟨congrArg Ip.host hself1, fun h' _ => ?_⟩
      simp only [hear, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · have hne : (ip.reasm.earliest != core.num.U64.MAX) = true := by simp [hear]
      simp only [hne, ↓reduceIte] at hself1
      obtain ⟨eff, heff, hself1⟩ := Library.bind_ok_inv hself1
      obtain ⟨i20, hi20, hself1⟩ := Library.bind_ok_inv hself1
      have heffVal : eff = core.cmp.impls.OrdU64.max now1 h2.now := by
        rw [← if_gt_eq_max]
        by_cases hgt : now1 > h2.now
        · simp only [hgt, ↓reduceIte, ok.injEq] at heff ⊢; exact heff.symm
        · simp only [hgt, ↓reduceIte, ok.injEq] at heff ⊢; exact heff.symm
      by_cases hle : i20 ≤ eff
      · simp only [hle, ↓reduceIte] at hself1
        obtain ⟨h2Eq, hexpTr⟩ := ip_expire_eq_self hself1
        refine ⟨h2Eq, fun h' hmaxEq => ?_⟩
        have heff' : (if now1 > h'.now then ok now1 else ok h'.now) = ok eff := by
          rw [heffVal, h2Eq, ← hmaxEq, ← if_gt_eq_max]
          split <;> rfl
        simp only [hne, ↓reduceIte]
        rw [heff', bind_ok, hi20, bind_ok]
        simp only [hle, ↓reduceIte]
        exact hexpTr h'
      · simp only [hle, ↓reduceIte, ok.injEq] at hself1
        have h2Eq : h2 = ip.host := congrArg Ip.host hself1
        refine ⟨h2Eq, fun h' hmaxEq => ?_⟩
        have heff' : (if now1 > h'.now then ok now1 else ok h'.now) = ok eff := by
          rw [heffVal, h2Eq, ← hmaxEq, ← if_gt_eq_max]
          split <;> rfl
        simp only [hne, ↓reduceIte]
        rw [heff', bind_ok, hi20, bind_ok]
        simp only [hle, ↓reduceIte]
  obtain ⟨h2Eq, hReasmTr⟩ := h2AndReasm
  subst h2Eq
  have hh2Mono : h1.now.val ≤ ip.host.now.val ∧
      ip.host.want_wake = h1.want_wake ∧ ip.host.ident4_wake = h1.ident4_wake ∧
      ip.host.last4 = h1.last4 ∧ ip.host.last4_until = h1.last4_until ∧
      ip.host.last6 = h1.last6 ∧ ip.host.last6_until = h1.last6_until := by
    split at hh2
    · obtain ⟨heq, hle⟩ := host_settle_owed_monotone hh2
      exact ⟨hle, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
    · cases Library.ok_inj hh2; exact ⟨le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hh1Eq, hh1Le⟩ := host_path_mtu_clock_monotone hh1
  have h1Fields : h1.want_wake = hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      h1.ident4_wake = hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      h1.last4 = hid.2.2.2.2.2.1 ∧ h1.last4_until = hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      h1.last6 = hid.2.2.2.2.2.2.1 ∧ h1.last6_until = hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
    rw [hh1Eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hidShape : hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = hr.want_wake ∧
      hid.2.2.2.2.2.1 = hr.last4 ∧ hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = hr.last4_until ∧
      hid.2.2.2.2.2.2.1 = hr.last6 ∧ hid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = hr.last6_until ∧
      hr.now.val ≤ hid.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val ∧
      (hr.ident4_wake = 0#u64 ∨ (now1 < hr.ident4_wake ∧ hr.now < hr.ident4_wake)) := by
    by_cases hz : hr.ident4_wake = 0#u64
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hhid
      subst hhid; exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, Or.inl hz⟩
    · have hne : (hr.ident4_wake != 0#u64) = true := by simp [hz]
      simp only [hne, ↓reduceIte] at hhid
      by_cases hle1 : hr.ident4_wake ≤ now1
      · exfalso; simp only [hle1, ↓reduceIte] at hhid
        obtain ⟨⟨_, _⟩, _, hhid⟩ := Library.bind_ok_inv hhid
        simp only [uncurry_apply_pair, ok.injEq] at hhid; subst hhid
        have : ip.host.ident4_wake = 0#u64 := hh2Mono.2.2.1.trans h1Fields.2.1
        have hhrId : hr.ident4_wake = ip.host.ident4_wake := by
          split at hhr
          · unfold Host.set_now at hhr; rw [Machines.call_time_eq, callNow_callNow_eq, bind_ok] at hhr
            obtain ⟨⟨_, _⟩, _, hhr⟩ := Library.bind_ok_inv hhr; simp only [uncurry_apply_pair] at hhr
            split at hhr <;> (cases Library.ok_inj hhr; rfl)
          · cases Library.ok_inj hhr; rfl
        exact hz (hhrId.trans this)
      · simp only [hle1, ↓reduceIte] at hhid
        by_cases hle2 : hr.ident4_wake ≤ hr.now
        · exfalso; simp only [hle2, ↓reduceIte] at hhid
          obtain ⟨⟨_, _⟩, _, hhid⟩ := Library.bind_ok_inv hhid
          simp only [uncurry_apply_pair, ok.injEq] at hhid; subst hhid
          have : ip.host.ident4_wake = 0#u64 := hh2Mono.2.2.1.trans h1Fields.2.1
          have hhrId : hr.ident4_wake = ip.host.ident4_wake := by
            split at hhr
            · unfold Host.set_now at hhr; rw [Machines.call_time_eq, callNow_callNow_eq, bind_ok] at hhr
              obtain ⟨⟨_, _⟩, _, hhr⟩ := Library.bind_ok_inv hhr; simp only [uncurry_apply_pair] at hhr
              split at hhr <;> (cases Library.ok_inj hhr; rfl)
            · cases Library.ok_inj hhr; rfl
          exact hz (hhrId.trans this)
        · simp only [hle2, ↓reduceIte, ok.injEq] at hhid; subst hhid
          have hlt1 : now1 < hr.ident4_wake := by
            have : ¬ (hr.ident4_wake.val ≤ now1.val) := hle1; show now1.val < hr.ident4_wake.val; omega
          have hlt2 : hr.now < hr.ident4_wake := by
            have : ¬ (hr.ident4_wake.val ≤ hr.now.val) := hle2; show hr.now.val < hr.ident4_wake.val; omega
          exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, Or.inr ⟨hlt1, hlt2⟩⟩
  have hhrWant : hr.want_wake = iw := by
    split at hhr
    · unfold Host.set_now at hhr; rw [Machines.call_time_eq, callNow_callNow_eq, bind_ok] at hhr
      obtain ⟨⟨_, _⟩, _, hhr⟩ := Library.bind_ok_inv hhr; simp only [uncurry_apply_pair] at hhr
      split at hhr <;> (cases Library.ok_inj hhr; rfl)
    · cases Library.ok_inj hhr; rfl
  have hiwEq : iw = ip.host.want_wake := (hh2Mono.2.1.trans (h1Fields.1.trans (hidShape.1.trans hhrWant))).symm
  subst hiwEq
  have hWantFut : ip.host.want_wake = core.num.U64.MAX ∨
      (now1 < ip.host.want_wake ∧ ip.host.now < ip.host.want_wake) := by
    by_cases hmax : ip.host.want_wake = core.num.U64.MAX
    · exact Or.inl hmax
    · right
      have hne : (ip.host.want_wake != core.num.U64.MAX) = true := by simp [hmax]
      simp only [hne, ↓reduceIte] at hiw
      obtain ⟨eff, heff, hiw⟩ := Library.bind_ok_inv hiw
      have heffVal : eff.val = max now1.val ip.host.now.val := by
        by_cases hgt : now1 > ip.host.now
        · simp only [hgt, ↓reduceIte, ok.injEq] at heff; subst heff
          have : ip.host.now.val < now1.val := hgt; omega
        · simp only [hgt, ↓reduceIte, ok.injEq] at heff; subst heff
          have : ¬ (ip.host.now.val < now1.val) := hgt; omega
      by_cases hz : ip.host.want_wake = 0#u64
      · exfalso; simp only [hz, ↓reduceIte] at hiw
        obtain ⟨lim, hlim, hiw⟩ := Library.bind_ok_inv hiw
        have hlimv : lim.val = U64.max - 1 := by
          have := Library.sub_val hlim; rw [LinkLayerState.u64_max_val] at this
          have h1v : (1#u64).val = 1 := rfl; omega
        have hmaxPos : 2 ≤ U64.max := by rw [LinkLayerState.u64_max_nat]; decide
        split at hiw
        · have hadd := Library.add_val hiw
          have h1v : (1#u64).val = 1 := rfl
          have h0v : (0#u64).val = 0 := rfl; omega
        · have hEq0 := Library.ok_inj hiw
          have : lim.val = 0 := by rw [hEq0]; rfl
          omega
      · simp only [hz, ↓reduceIte] at hiw
        by_cases hle : ip.host.want_wake ≤ eff
        · exfalso; simp only [hle, ↓reduceIte, ok.injEq] at hiw; exact hmax hiw.symm
        · have : ¬ (ip.host.want_wake.val ≤ eff.val) := hle
          exact ⟨by show now1.val < ip.host.want_wake.val; omega,
            by show ip.host.now.val < ip.host.want_wake.val; omega⟩
  have hRouteEq : hr = ip.host ∧
      ((ip.host.routes4_len ||| ip.host.routes6_len) ≠ 0#usize →
        ip.host.now = now1 ∧ now1 < ip.host.last4_until ∧ now1 < ip.host.last6_until) := by
    by_cases hz : (ip.host.routes4_len ||| ip.host.routes6_len) = 0#usize
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hhr
      exact ⟨hhr.symm, fun h => (h hz).elim⟩
    · have hne : ((ip.host.routes4_len ||| ip.host.routes6_len) != 0#usize) = true := by simp [hz]
      simp only [hne, ↓reduceIte] at hhr
      have hhrEq : hr = ip.host := by
        have hsn0 := hhr
        unfold Host.set_now at hhr
        rw [Machines.call_time_eq, callNow_callNow_eq, bind_ok] at hhr
        obtain ⟨⟨p4, u4⟩, hp4, hhr⟩ := Library.bind_ok_inv hhr; simp only [uncurry_apply_pair] at hhr
        have hhrNow : hr.now = now1 := by split at hhr <;> (cases Library.ok_inj hhr; rfl)
        have hnowEq : ip.host.now = hr.now := by
          have hle1 : hr.now.val ≤ h1.now.val := Nat.le_trans hidShape.2.2.2.2.2.1 hh1Le
          have hle2 : h1.now.val ≤ ip.host.now.val := hh2Mono.1
          -- check if ip.host.now > now1: impossible because Host.set_now sets hr.now := now1
          -- and every subsequent Host.tick at now1 leaves now = now1!
          have htickNoop : ∀ {a b : IpWrapStackHost R MB} {r : U64},
              a.now = now1 → Host.tick (ipMem R MB) a now1 = ok (r, b) → b.now = now1 := by
            intro a b r ha ht
            unfold Host.tick at ht
            rw [Machines.call_time_eq, hnow1_def, callNow_callNow_eq, ← hnow1_def, bind_ok, ha] at ht
            have hnot : ¬ (now1 > now1) := lt_irrefl _
            simp only [hnot, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2, ha]
          have hidNow : hid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = now1 := by
            rcases hidShape.2.2.2.2.2.2 with hzId | ⟨hlt1, hlt2⟩
            · simp only [hzId, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hhid
              subst hhid; exact hhrNow
            · have hneId : (hr.ident4_wake != 0#u64) = true := by
                have hnz : hr.ident4_wake ≠ 0#u64 := by
                  intro h0
                  have : now1.val < hr.ident4_wake.val := hlt1
                  rw [h0] at this; simp at this
                simp [hnz]
              simp only [hneId, not_le_of_gt hlt1, not_le_of_gt hlt2, ↓reduceIte, ok.injEq] at hhid
              subst hhid; exact hhrNow
          have hh1Now : h1.now = now1 := by
            unfold Host.path_mtu_clock at hh1
            split at hh1
            · obtain ⟨⟨_, hx⟩, ht, hh1⟩ := Library.bind_ok_inv hh1
              cases Library.ok_inj hh1; exact htickNoop hidNow ht
            · cases Library.ok_inj hh1; exact hidNow
          have hh2Now : ip.host.now = now1 := by
            split at hh2
            · unfold Host.settle_owed at hh2
              obtain ⟨⟨_, _⟩, _, hh2⟩ := Library.bind_ok_inv hh2; simp only [uncurry_apply_pair] at hh2
              obtain ⟨_, _, hh2⟩ := Library.bind_ok_inv hh2
              obtain ⟨_, _, hh2⟩ := Library.bind_ok_inv hh2
              simp only [lift, bind_ok] at hh2
              obtain ⟨⟨_, _⟩, _, hh2⟩ := Library.bind_ok_inv hh2; simp only [uncurry_apply_pair] at hh2
              split at hh2
              · obtain ⟨⟨_, hx⟩, ht, hh2⟩ := Library.bind_ok_inv hh2
                cases Library.ok_inj hh2; apply htickNoop _ ht; exact hh1Now
              · have := congrArg Host.now (Library.ok_inj hh2)
                rw [← this]; exact hh1Now
            · cases Library.ok_inj hh2; exact hh1Now
          exact hh2Now.trans hhrNow.symm
        have hl4 : hr.last4 = ip.host.last4 := (hh2Mono.2.2.2.1.trans (h1Fields.2.2.1.trans hidShape.2.1)).symm
        have hu4 : hr.last4_until = ip.host.last4_until :=
          (hh2Mono.2.2.2.2.1.trans (h1Fields.2.2.2.1.trans hidShape.2.2.1)).symm
        have hl6 : hr.last6 = ip.host.last6 :=
          (hh2Mono.2.2.2.2.2.1.trans (h1Fields.2.2.2.2.1.trans hidShape.2.2.2.1)).symm
        have hu6 : hr.last6_until = ip.host.last6_until :=
          (hh2Mono.2.2.2.2.2.2.trans (h1Fields.2.2.2.2.2.trans hidShape.2.2.2.2.1)).symm
        split at hhr
        · cases Library.ok_inj hhr
          cases ip with | mk hst r d rt fv =>
            dsimp only at hnowEq hl4 hu4 hl6 hu6; cases hst; simp only at hnowEq hl4 hu4 hl6 hu6
            subst hnowEq hl4 hu4 hl6 hu6; rfl
        · cases Library.ok_inj hhr
          cases ip with | mk hst r d rt fv =>
            dsimp only at hnowEq hl4 hu4; cases hst; simp only at hnowEq hl4 hu4
            subst hnowEq hl4 hu4; rfl
      rw [hhrEq] at hhr
      exact ⟨hhrEq, fun _ => set_now_eq_self_inv (by rw [← hnow1_def]; exact hhr)⟩
  obtain ⟨hhrEq, hRouteParts⟩ := hRouteEq
  subst hhrEq
  have hidEq : hid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ip.host.now := by
    rcases hidShape.2.2.2.2.2.2 with hzId | ⟨hlt1, hlt2⟩
    · simp only [hzId, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hhid
      subst hhid; rfl
    · have hneId : (ip.host.ident4_wake != 0#u64) = true := by
        have hne0 : ip.host.ident4_wake ≠ 0#u64 := by
          intro h0; have : now1.val < ip.host.ident4_wake.val := hlt1; rw [h0] at this; simp at this
        simp [hne0]
      simp only [hneId, not_le_of_gt hlt1, not_le_of_gt hlt2, ↓reduceIte, ok.injEq] at hhid
      subst hhid; rfl
  have hh1NowEq : h1.now = ip.host.now := by
    apply UScalar.eq_of_val_eq
    have hleA := hh1Le; dsimp only at hleA; rw [hidEq] at hleA
    have hleB := hh2Mono.1; omega
  have hh1Full : h1 = ip.host := by
    rcases hidShape.2.2.2.2.2.2 with hzId | ⟨hlt1, hlt2⟩
    · simp only [hzId, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hhid
      subst hhid; rw [hh1Eq, hh1NowEq]; rw [← hzId]
    · have hneId : (ip.host.ident4_wake != 0#u64) = true := by
        have hne0 : ip.host.ident4_wake ≠ 0#u64 := by
          intro h0; have : now1.val < ip.host.ident4_wake.val := hlt1; rw [h0] at this; simp at this
        simp [hne0]
      simp only [hneId, not_le_of_gt hlt1, not_le_of_gt hlt2, ↓reduceIte, ok.injEq] at hhid
      subst hhid; rw [hh1Eq, hh1NowEq]
  subst hh1Full
  -- Now construct Ip.prepare (ipMem R MB) ip' tick = ok (none, ip') directly!
  have hNowEq : ip'.host.now = core.cmp.impls.OrdU64.max now1 ip.host.now := by
    apply f.now_eq
    intro hr6
    have ⟨hnow, _, _⟩ := hRouteParts (or_ne_zero_of_right hr6)
    exact le_of_eq (congrArg UScalar.val hnow)
  have hEffEq : core.cmp.impls.OrdU64.max now1 ip'.host.now =
      core.cmp.impls.OrdU64.max now1 ip.host.now := by
    apply UScalar.eq_of_val_eq
    rw [hNowEq]; simp only [core.cmp.impls.OrdU64.max_val]; omega
  have hNowGe : now1.val ≤ ip'.host.now.val := by
    rw [hNowEq, core.cmp.impls.OrdU64.max_val]; omega
  have hWant' : (if ip'.host.want_wake != core.num.U64.MAX then do
      let eff ← if now1 > ip'.host.now then ok now1 else ok ip'.host.now
      if ip'.host.want_wake = 0#u64 then
        let i1 ← core.num.U64.MAX - 1#u64
        if eff < i1 then eff + 1#u64 else ok i1
      else if ip'.host.want_wake ≤ eff then ok core.num.U64.MAX else ok ip'.host.want_wake
    else ok ip'.host.want_wake) = ok ip'.host.want_wake := by
    rw [f.want_wake]
    rcases hWantFut with hmax | ⟨ht, hh⟩
    · simp [hmax]
    · have hlt' : ip'.host.now < ip.host.want_wake := by
        show ip'.host.now.val < ip.host.want_wake.val
        rw [hNowEq, core.cmp.impls.OrdU64.max_val]
        have : now1.val < ip.host.want_wake.val := ht
        have : ip.host.now.val < ip.host.want_wake.val := hh; omega
      by_cases hmax : ip.host.want_wake = core.num.U64.MAX
      · simp [hmax]
      · have hnz : ip.host.want_wake ≠ 0#u64 := by
          intro h0; have : now1.val < ip.host.want_wake.val := ht; rw [h0] at this; simp at this
        have hne : (ip.host.want_wake != core.num.U64.MAX) = true := by simp [hmax]
        have hnotgt : ¬ (now1 > ip'.host.now) := by
          intro hgt; have : ip'.host.now.val < now1.val := hgt; omega
        simp only [hne, hnotgt, hnz, not_le_of_gt hlt', ↓reduceIte, bind_ok]
  have hRoutes' : (if (ip'.host.routes4_len ||| ip'.host.routes6_len) != 0#usize then
      Host.set_now (ipMem R MB) ip'.host now1 else ok ip'.host) = ok ip'.host := by
    by_cases hz : (ip'.host.routes4_len ||| ip'.host.routes6_len) = 0#usize
    · simp [hz]
    · have hne : (ip.host.routes4_len ||| ip.host.routes6_len) ≠ 0#usize := by
        rwa [← f.routes4_len, ← f.routes6_len]
      obtain ⟨hnow, hlt4, hlt6⟩ := hRouteParts hne
      have hnow' : ip'.host.now = now1 := by
        rw [hNowEq, hnow]; apply UScalar.eq_of_val_eq; simp [core.cmp.impls.OrdU64.max_val]
      have hneB : ((ip'.host.routes4_len ||| ip'.host.routes6_len) != 0#usize) = true := by simp [hz]
      simp only [hneB, ↓reduceIte]
      rw [hnow1_def]
      exact set_now_eq_self_of_parts (by rw [← hnow1_def]; exact hnow')
        (f.last4_until_gt hlt4) (f.last6_until_gt hlt6)
  have hPmtu' : Host.path_mtu_clock (ipMem R MB) ip'.host now1 = ok ip'.host := by
    unfold Host.path_mtu_clock
    split
    · unfold Host.tick
      rw [Machines.call_time_eq, hnow1_def, callNow_callNow_eq, ← hnow1_def, bind_ok]
      have hnotgt : ¬ (now1 > ip'.host.now) := by
        intro hgt; have : ip'.host.now.val < now1.val := hgt; omega
      simp only [hnotgt, ↓reduceIte, bind_ok, uncurry_apply_pair]
    · rfl
  have hOwed' : (if ip'.host.icmp.len != 0#usize then
      Host.settle_owed (ipMem R MB) ip'.host now1 else ok ip'.host) = ok ip'.host := by
    by_cases hz : ip'.host.icmp.len = 0#usize
    · simp [hz]
    · have hneB : (ip'.host.icmp.len != 0#usize) = true := by simp [hz]
      simp only [hneB, ↓reduceIte]
      have hneB0 : (ip.host.icmp.len != 0#usize) = true := by rwa [← f.icmp]
      simp only [hneB0, ↓reduceIte] at hh2
      rw [hnow1_def]
      exact settle_owed_transfer f (by rw [← hnow1_def]; exact hEffEq)
        (by rw [← hnow1_def]; exact hh2)
  have hReasm' : (if ip'.reasm.earliest != core.num.U64.MAX then do
      let eff ← if now1 > ip'.host.now then ok now1 else ok ip'.host.now
      let i20 ← reasm.Reassembly.wake (ipMem R MB) ip'.reasm
      if i20 ≤ eff then Ip.expire (ipMem R MB) ip' eff else ok ip'
    else ok ip') = ok ip' := by
    have hEqIp : ({ ip with host := ip'.host } : StackDriven.IpState R MB) = ip' := by
      cases ip; cases ip'
      have hr := f.reasm; have hd := f.deferred_at; have hrt := f.retry; have hfv := f.failed_v6
      simp only at hr hd hrt hfv
      subst hr hd hrt hfv; rfl
    rw [f.reasm]
    simpa only [hEqIp] using hReasmTr ip'.host hEffEq
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) ip' tick = ok (none, ip')
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [Machines.call_time_eq, ← hnow1_def, bind_ok, hWant', bind_ok]
  simp only [lift, bind_ok]
  rw [hRoutes', bind_ok]
  rcases hidShape.2.2.2.2.2.2 with h0 | ⟨ht, hh⟩
  case' inl =>
    have h0' : ip'.host.ident4_wake = 0#u64 := f.ident4_wake.trans h0
    simp only [h0', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    rw [← h0']
  case' inr =>
    have hlt' : ip'.host.now < ip'.host.ident4_wake := by
      rw [f.ident4_wake]; show ip'.host.now.val < ip.host.ident4_wake.val
      rw [hNowEq, core.cmp.impls.OrdU64.max_val]
      have : now1.val < ip.host.ident4_wake.val := ht
      have : ip.host.now.val < ip.host.ident4_wake.val := hh; omega
    have hlt1' : now1 < ip'.host.ident4_wake := by rw [f.ident4_wake]; exact ht
    have hneId : (ip'.host.ident4_wake != 0#u64) = true := by
      have hne0 : ip'.host.ident4_wake ≠ 0#u64 := by
        intro h0; have : now1.val < ip'.host.ident4_wake.val := hlt1'; rw [h0] at this; simp at this
      simp [hne0]
    simp only [hneId, ↓reduceIte, not_le_of_gt hlt1', not_le_of_gt hlt', bind_ok, uncurry_apply_pair]
  all_goals
    change (do let h1 ← Host.path_mtu_clock (ipMem R MB) ip'.host now1; _) = ok (none, ip')
    rw [hPmtu', bind_ok, hOwed', bind_ok, hReasm', bind_ok, f.icmp, ho, bind_ok]
    cases o with
    | none => rfl
    | some unit =>
      rw [hEffEq, f.retry, f.deferred_at]
      cases hret : ip.retry with
      | none =>
        simp only [hret] at hprep ⊢
        by_cases heq : ip.deferred_at = core.cmp.impls.OrdU64.max now1 ip.host.now
        · simp only [heq, ↓reduceIte]
        · simp only [heq, ↓reduceIte] at hprep
          cases (Library.ok_pair_inj hprep).1
      | some p =>
        rcases p with ⟨hop, retry⟩
        simp only [hret] at hprep ⊢
        obtain ⟨b3, hb3, hprep⟩ := Library.bind_ok_inv hprep
        refine bind_eq_of_eq hb3 ?_
        cases b3 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hprep
          obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
          cases (Library.ok_pair_inj hprep).1
        | true =>
          simp only [↓reduceIte] at hprep ⊢
          cases retry with
          | OnLowerProgress => rfl
          | At due =>
            by_cases hge : core.cmp.impls.OrdU64.max now1 ip.host.now ≥ due
            · simp only [hge, ↓reduceIte] at hprep
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
              cases (Library.ok_pair_inj hprep).1
            · simp only [hge, ↓reduceIte]


#print axioms ip_wrap_keeps_prepare_none

end StackGlue.Poll

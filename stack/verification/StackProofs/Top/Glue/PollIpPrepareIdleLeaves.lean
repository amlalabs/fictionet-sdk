import StackProofs.Top.Glue.PollIpPrepareIdleSend
import IpLayer.Top.LaterClock
import IpLayer.Top.NoneDue

/-! Stage 6 (`Ip.end_slot`, `Ip.expire_loop`, `Ip.expire`) preservation and
fixed-point leaves for native `Ip.prepare` returning `none`, re-exporting
`PollIpPrepareIdleStages`, `PollIpPrepareIdleRing`, and `PollIpPrepareIdleSend`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev StackIpState (R MB : Usize) := StackDriven.IpState R MB
private abbrev StackReasm (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R)
    (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section ExpireLeaves

variable {R MB : Usize}

private theorem reasm_free_keeps_slots
    {r r' : StackReasm R MB} {atIdx : Usize}
    (hRun : reasm.Reassembly.free (ipMem R MB) r atIdx = ok r') :
    r'.count = r.count ∧
    atIdx.val < 4 ∧
    (∀ (j : Nat) (hj : j < 4),
      (j = atIdx.val → (r'.slots.val[j]'(by simp; omega)).phase = .Free) ∧
      (j ≠ atIdx.val → r'.slots.val[j]'(by simp; omega) = r.slots.val[j]'(by simp; omega))) ∧
    (r.count.val ≤ 4 → r'.earliest.val = IpLayerReassemble.minWake (r'.slots.val.take r'.count.val)) := by
  unfold reasm.Reassembly.free at hRun
  obtain ⟨s, hRef, hRun⟩ := Library.bind_ok_inv hRun
  have hS : s = r.slots.to_slice := (Library.ok_inj hRef).symm
  obtain ⟨s1, hIdx, hRun⟩ := Library.bind_ok_inv hRun
  have hAtLt4 : atIdx.val < 4 := by
    unfold Slice.index_usize at hIdx
    cases hFound : s.val[atIdx.val]? with
    | none => simp [hFound] at hIdx
    | some _ =>
      have hLt : atIdx.val < s.val.length := (List.getElem?_eq_some_iff.mp hFound).1
      rw [hS] at hLt; simpa [Array.to_slice] using hLt
  obtain ⟨t, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨⟨s2, backSl⟩, hMut, hRun⟩ := Library.bind_ok_inv hRun
  simp only [uncurry_apply_pair] at hRun
  obtain ⟨⟨s3, idxBack⟩, hIdxMut, hRun⟩ := Library.bind_ok_inv hRun
  simp only [uncurry_apply_pair] at hRun
  obtain ⟨sRef, backRef, hRefEq, hMutEq, hBackRef⟩ :=
    (StackDriven.ipMem_laws (R := R) (MB := MB)).lawSl r.slots
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hMut.symm.trans hMutEq))
  have hS2 : s2 = r.slots.to_slice := (Library.ok_inj hRefEq).symm
  obtain ⟨⟨s3', idxBack'⟩, hIMOk, hS3Eq, hIMBack⟩ := Library.ok_of_spec
    (Slice.index_mut_usize_spec s2 atIdx (by rw [hS2]; simpa [Slice.length, Array.to_slice] using hAtLt4))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hIdxMut.symm.trans hIMOk))
  let newSl := idxBack { s3 with phase := .Free }
  have hNewVal : newSl.val = r.slots.val.set atIdx.val { s3 with phase := .Free } := by
    simp [newSl, hIMBack, Slice.set, Slice.setAtNat, Slice.from_val, hS2, Array.to_slice]
  have hNewLen : newSl.length = s2.length := by
    rw [Slice.length, hNewVal, List.length_set, hS2]; simp [Slice.length, Array.to_slice]
  have hBackSlRef : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backSl newSl) = ok newSl :=
    hBackRef newSl hNewLen
  have hBackSlVal : (backSl newSl).val = r.slots.val.set atIdx.val { s3 with phase := .Free } := by
    have hEq : (backSl newSl).to_slice = newSl := Library.ok_inj hBackSlRef
    simpa [Array.to_slice] using (congrArg Slice.val hEq).trans hNewVal
  have hRecount : ∃ e, r' = { r with memory := t, slots := backSl newSl, earliest := e } ∧
      (r.count.val ≤ 4 → e.val = IpLayerReassemble.minWake (newSl.val.take r.count.val)) := by
    by_cases hCnt : r.count.val ≤ 4
    · obtain ⟨e, hRec, hEv⟩ := IpLayerReassemble.reasm_recount_spec (ipMem R MB)
        { r with memory := t, slots := backSl newSl } newSl hBackSlRef
        (by rw [hNewLen, hS2]; simpa [Slice.length, Array.to_slice] using hCnt)
      cases Library.ok_inj (hRec.symm.trans hRun)
      exact ⟨e, rfl, fun _ => hEv⟩
    · unfold reasm.Reassembly.recount at hRun
      obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
      obtain ⟨e, _, hOk⟩ := Library.bind_ok_inv hRun
      cases Library.ok_inj hOk
      exact ⟨e, rfl, fun h => (hCnt h).elim⟩
  obtain ⟨e, rfl, hEv⟩ := hRecount
  refine ⟨rfl, hAtLt4, fun j hj => ⟨?_, ?_⟩, fun h => by dsimp only; rw [hBackSlVal, ← hNewVal]; exact hEv h⟩
  · intro hEq; subst hEq; simp only [hBackSlVal, List.getElem_set_self]
  · intro hNe; simp only [hBackSlVal, List.getElem_set_ne (Ne.symm hNe)]

/-- Native `Ip.end_slot` preserves `IpExpireHostFrame`, `deferred_at`, `retry`,
`reasm.count`, keeps the later of `host.now` and `callNow eff`, frees slot `atIdx` without
changing any other slot, and preserves `IpIcmpRingWf` and `IpHeadFitsAt`. -/
theorem end_slot_keeps_frame_and_head
    {s s' : StackIpState R MB} {atIdx : Usize} {eff : U64} {entries : Slice Pmtu6}
    (hRun : Ip.end_slot (ipMem R MB) s atIdx eff = ok s') :
    IpExpireHostFrame s.host s'.host ∧
    s'.host.now.val = max s.host.now.val (Machines.callNow eff).val ∧
    s'.deferred_at = s.deferred_at ∧ s'.retry = s.retry ∧
    s'.reasm.count = s.reasm.count ∧
    atIdx.val < 4 ∧
    (∀ (j : Nat) (hj : j < 4),
      (j = atIdx.val → (s'.reasm.slots.val[j]'(by simp; omega)).phase = .Free) ∧
      (j ≠ atIdx.val → s'.reasm.slots.val[j]'(by simp; omega) = s.reasm.slots.val[j]'(by simp; omega))) ∧
    (s.reasm.count.val ≤ 4 →
      s'.reasm.earliest.val = IpLayerReassemble.minWake (s'.reasm.slots.val.take s'.reasm.count.val)) ∧
    (IpPmtu6Floor s.host →
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
      IpIcmpRingWf s.host.icmp →
      IpHeadFitsAt (ipMem R MB) s.host.icmp entries s.host.payload_max.2 eff s.host.config.path_mtu_expiry_ms.2 →
      IpIcmpRingWf s'.host.icmp ∧
      IpHeadFitsAt (ipMem R MB) s'.host.icmp entries s'.host.payload_max.2 eff s'.host.config.path_mtu_expiry_ms.2) := by
  unfold Ip.end_slot at hRun
  rw [Machines.call_time_eq, bind_ok] at hRun
  obtain ⟨moved, pick, hRun⟩ := Library.bind_ok_inv hRun
  have hMoved := IpLayerHost.later_clock_val pick
  obtain ⟨slot, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨b, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨h1, hHost, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨r1, hFree, hOk⟩ := Library.bind_ok_inv hRun
  cases Library.ok_inj hOk
  obtain ⟨hCnt, hAt4, hSlots, hEarl⟩ := reasm_free_keeps_slots hFree
  have hHostPost : IpExpireHostFrame s.host h1 ∧ h1.now = moved ∧
      (IpPmtu6Floor s.host →
        (∀ (j : Nat) (hj : j < entries.val.length),
          (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
        IpIcmpRingWf s.host.icmp →
        IpHeadFitsAt (ipMem R MB) s.host.icmp entries s.host.payload_max.2 eff s.host.config.path_mtu_expiry_ms.2 →
        IpIcmpRingWf h1.icmp ∧
        IpHeadFitsAt (ipMem R MB) h1.icmp entries h1.payload_max.2 eff h1.config.path_mtu_expiry_ms.2) := by
    by_cases hCond : (b && decide (slot.head > 0#usize)) = true
    · simp only [hCond, ↓reduceIte] at hHost
      cases hVer : slot.key.version with
      | V4 =>
        rw [hVer] at hHost
        obtain ⟨hFr, hNow, hRest⟩ := v4_timed_out_keeps_frame_and_head
          (h := { s.host with now := moved }) (entries := entries) (eff := eff) hHost
        exact ⟨⟨hFr.config, hFr.last4, hFr.last6, hFr.payload_max, hFr.routes4_len, hFr.routes6_len,
            hFr.last4_until, hFr.last6_until, hFr.want_wake, hFr.pmtu6, hFr.path_mtu_entries,
            hFr.has_pmtu4, hFr.has_pmtu6, hFr.ident4_wake⟩,
          hNow, fun hFl hEnt hWf hHd =>
            hRest ⟨hFl.payloadFloor, hFl.payloadAdd, hFl.pmtu6Entries⟩ hEnt hWf hHd⟩
      | V6 =>
        rw [hVer] at hHost
        obtain ⟨hFr, hNow, hRest⟩ := v6_timed_out_keeps_frame_and_head
          (h := { s.host with now := moved }) (entries := entries) (eff := eff) hHost
        exact ⟨⟨hFr.config, hFr.last4, hFr.last6, hFr.payload_max, hFr.routes4_len, hFr.routes6_len,
            hFr.last4_until, hFr.last6_until, hFr.want_wake, hFr.pmtu6, hFr.path_mtu_entries,
            hFr.has_pmtu4, hFr.has_pmtu6, hFr.ident4_wake⟩,
          hNow, fun hFl hEnt hWf hHd =>
            hRest ⟨hFl.payloadFloor, hFl.payloadAdd, hFl.pmtu6Entries⟩ hEnt hWf hHd⟩
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hHost
      cases hHost
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
        fun _ _ hw hf => ⟨hw, hf⟩⟩
  exact ⟨hHostPost.1, by rw [hHostPost.2.1]; exact hMoved, rfl, rfl, hCnt, hAt4, hSlots, hEarl, hHostPost.2.2⟩

/-- If every slot `< s.reasm.count` is unexpired at `callNow eff`, then
`Ip.expire` is an exact fixed point (`Ip.expire mem s eff = ok s`). -/
theorem ip_expire_fixed_of_unexpired
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {eff : U64}
    (hUnexp : ∀ (j : Usize), j.val < s.reasm.count.val →
      reasm.Reassembly.expired mem s.reasm j (Machines.callNow eff) = ok false) :
    Ip.expire mem s eff = ok s := by
  have hLoop : ∀ (fuel : Nat) (k : Usize), s.reasm.count.val - k.val = fuel →
      Ip.expire_loop mem s (Machines.callNow eff) k =
        ok (s.host, s.reasm.memory, s.reasm.slots, s.reasm.count, s.reasm.data_max,
          s.reasm.holding, s.reasm.earliest, s.deferred_at, s.retry, s.failed_v6) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk
      rw [Ip.expire_loop]
      have hNotLt : ¬ (k < s.reasm.count) := fun h => by have : k.val < s.reasm.count.val := h; omega
      simp only [hNotLt, ↓reduceIte]
    | succ f ih =>
      intro k hk
      rw [Ip.expire_loop]
      have hLt : k < s.reasm.count := by show k.val < s.reasm.count.val; omega
      simp only [hLt, ↓reduceIte, hUnexp k hLt, bind_ok, Bool.false_eq_true]
      obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hk1, bind_ok]
      have h1 : (1#usize).val = 1 := rfl
      exact ih k1 (by omega)
  unfold Ip.expire
  rw [Machines.call_time_eq, bind_ok, hLoop s.reasm.count.val 0#usize (by simp), bind_ok]
  simp only [uncurry_apply_pair]

/-- Unconditional postcondition and idempotence of `Ip.expire (ipMem R MB)`,
plus conditional `IpIcmpRingWf` and `IpHeadFitsAt` preservation. -/
theorem ip_expire_post
    {s s' : StackIpState R MB} {eff : U64} {entries : Slice Pmtu6}
    (hEffLt : eff.val < U64.max)
    (hRun : Ip.expire (ipMem R MB) s eff = ok s') :
    IpExpireHostFrame s.host s'.host ∧
    (s'.host.now = s.host.now ∨ s'.host.now = eff) ∧
    s'.deferred_at = s.deferred_at ∧ s'.retry = s.retry ∧
    s'.reasm.count = s.reasm.count ∧
    (∀ (j : Usize), j.val < s'.reasm.count.val →
      reasm.Reassembly.expired (ipMem R MB) s'.reasm j (Machines.callNow eff) = ok false) ∧
    (∀ (j : Nat) (hj : j < s'.reasm.slots.val.length),
      (s'.reasm.slots.val[j]'hj).phase.isActive = true →
      s'.reasm.slots.val[j]'hj = s.reasm.slots.val[j]'(by simpa using hj)) ∧
    (s'.reasm.earliest = s.reasm.earliest ∧ s'.reasm.slots = s.reasm.slots ∨
      (s.reasm.count.val ≤ 4 →
        s'.reasm.earliest.val = IpLayerReassemble.minWake (s'.reasm.slots.val.take s'.reasm.count.val))) ∧
    Ip.expire (ipMem R MB) s' eff = ok s' ∧
    (IpPmtu6Floor s.host →
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
      IpIcmpRingWf s.host.icmp →
      IpHeadFitsAt (ipMem R MB) s.host.icmp entries s.host.payload_max.2 eff s.host.config.path_mtu_expiry_ms.2 →
      IpIcmpRingWf s'.host.icmp ∧
      IpHeadFitsAt (ipMem R MB) s'.host.icmp entries s'.host.payload_max.2 eff s'.host.config.path_mtu_expiry_ms.2) := by
  have hEffClamp : Machines.callNow eff = eff := Machines.callNow_of_lt hEffLt
  have hLoop : ∀ (fuel : Nat) (s0 : StackIpState R MB) (k : Usize),
      s0.reasm.count.val - k.val = fuel →
      (∀ (j : Usize), j.val < k.val →
        reasm.Reassembly.expired (ipMem R MB) s0.reasm j eff = ok false) →
      Ip.expire_loop (ipMem R MB) s0 eff k =
        ok (s'.host, s'.reasm.memory, s'.reasm.slots, s'.reasm.count, s'.reasm.data_max,
          s'.reasm.holding, s'.reasm.earliest, s'.deferred_at, s'.retry, s'.failed_v6) →
      IpExpireHostFrame s0.host s'.host ∧
      (s'.host.now = s0.host.now ∨ s'.host.now = eff) ∧
      s'.deferred_at = s0.deferred_at ∧ s'.retry = s0.retry ∧
      s'.reasm.count = s0.reasm.count ∧
      (∀ (j : Usize), j.val < s'.reasm.count.val →
        reasm.Reassembly.expired (ipMem R MB) s'.reasm j eff = ok false) ∧
      (∀ (j : Nat) (hj : j < s'.reasm.slots.val.length),
        (s'.reasm.slots.val[j]'hj).phase.isActive = true →
        s'.reasm.slots.val[j]'hj = s0.reasm.slots.val[j]'(by simpa using hj)) ∧
      (s'.reasm.earliest = s0.reasm.earliest ∧ s'.reasm.slots = s0.reasm.slots ∨
        (s0.reasm.count.val ≤ 4 →
          s'.reasm.earliest.val = IpLayerReassemble.minWake (s'.reasm.slots.val.take s'.reasm.count.val))) ∧
      (IpPmtu6Floor s0.host →
        (∀ (j : Nat) (hj : j < entries.val.length),
          (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
        IpIcmpRingWf s0.host.icmp →
        IpHeadFitsAt (ipMem R MB) s0.host.icmp entries s0.host.payload_max.2 eff s0.host.config.path_mtu_expiry_ms.2 →
        IpIcmpRingWf s'.host.icmp ∧
        IpHeadFitsAt (ipMem R MB) s'.host.icmp entries s'.host.payload_max.2 eff s'.host.config.path_mtu_expiry_ms.2) := by
    intro fuel
    induction fuel with
    | zero =>
      intro s0 k hk hPrev hL
      rw [Ip.expire_loop] at hL
      have hNotLt : ¬ (k < s0.reasm.count) := fun h => by have : k.val < s0.reasm.count.val := h; omega
      simp only [hNotLt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hL
      obtain ⟨hH, hM, hSl, hC, hDm, hHo, hE, hDef, hRet, hFv⟩ := hL
      have hSame : s' = s0 := by
        cases s'; cases s0; rename_i r1 _ _ _ r2 _ _ _; cases r1; cases r2
        simp_all
      subst hSame
      refine ⟨.refl s'.host, Or.inl rfl, rfl, rfl, rfl,
        fun j hj => hPrev j (by omega), fun _ _ _ => rfl, Or.inl ⟨rfl, rfl⟩, fun _ _ hw hf => ⟨hw, hf⟩⟩
    | succ f ih =>
      intro s0 k hk hPrev hL
      rw [Ip.expire_loop] at hL
      have hLt : k < s0.reasm.count := by show k.val < s0.reasm.count.val; omega
      simp only [hLt, ↓reduceIte] at hL
      obtain ⟨b, hExp, hL⟩ := Library.bind_ok_inv hL
      obtain ⟨s1, hStep, hL⟩ := Library.bind_ok_inv hL
      obtain ⟨k1, hk1, hRest⟩ := Library.bind_ok_inv hL
      have hk1v : k1.val = k.val + 1 := by
        obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        cases Library.ok_inj (hk1.symm.trans hZ); exact hVal
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hStep; subst hStep
        exact ih s0 k1 (by omega)
          (fun j hj => by
            by_cases hjk : j.val < k.val
            · exact hPrev j hjk
            · have : j = k := UScalar.eq_of_val_eq (by omega)
              subst this; exact hExp) hRest
      | true =>
        simp only [↓reduceIte] at hStep
        obtain ⟨hFr1, hNow1, hDef1, hRet1, hCnt1, hAt4, hSl1, hEarl1, hHd1⟩ :=
          end_slot_keeps_frame_and_head (entries := entries) hStep
        have hPrev1 : ∀ (j : Usize), j.val < k1.val →
            reasm.Reassembly.expired (ipMem R MB) s1.reasm j eff = ok false := by
          intro j hj
          by_cases hjk : j.val = k.val
          · have hPhaseFree : (s1.reasm.slots.val[j.val]'(by simp; omega)).phase = .Free :=
              (hSl1 j.val (by omega)).1 hjk
            obtain ⟨x, hx, hxEq⟩ := Library.ok_of_spec
              (Slice.index_usize_spec s1.reasm.slots.to_slice j
                (by simp [Slice.length, Array.to_slice]; omega))
            have hXFree : x.phase = .Free := by
              rw [hxEq]; simpa [Array.to_slice] using hPhaseFree
            unfold reasm.Reassembly.expired
            change (do let sl ← ok s1.reasm.slots.to_slice; _) = ok false
            rw [bind_ok, hx, bind_ok, hXFree]; simp
          · have hOld := hPrev j (by omega)
            have hSlEq : s1.reasm.slots.val[j.val]'(by simp; omega) =
                s0.reasm.slots.val[j.val]'(by simp; omega) :=
              (hSl1 j.val (by omega)).2 hjk
            unfold reasm.Reassembly.expired at hOld ⊢
            change (do let sl ← ok s0.reasm.slots.to_slice; _) = ok false at hOld
            change (do let sl ← ok s1.reasm.slots.to_slice; _) = ok false
            rw [bind_ok] at hOld ⊢
            obtain ⟨sl0, hI0, hRest0⟩ := Library.bind_ok_inv hOld
            obtain ⟨sl1, hI1, hSl1Eq⟩ := Library.ok_of_spec
              (Slice.index_usize_spec s1.reasm.slots.to_slice j
                (by simp [Slice.length, Array.to_slice]; omega))
            obtain ⟨sl0', hI0Ok, hSl0Eq⟩ := Library.ok_of_spec
              (Slice.index_usize_spec s0.reasm.slots.to_slice j
                (by simp [Slice.length, Array.to_slice]; omega))
            cases Library.ok_inj (hI0.symm.trans hI0Ok)
            have hSameSl : sl1 = sl0 := by
              rw [hSl1Eq, hSl0Eq]; simpa [Array.to_slice] using hSlEq
            rw [hI1, bind_ok, hSameSl]; exact hRest0
        obtain ⟨hFr2, hNow2, hDef2, hRet2, hCnt2, hUn2, hAct2, hEarl2, hHd2⟩ :=
          ih s1 k1 (by have : s1.reasm.count.val = s0.reasm.count.val := congrArg UScalar.val hCnt1; omega)
            hPrev1 hRest
        refine ⟨hFr1.trans hFr2, ?_, hDef2.trans hDef1, hRet2.trans hRet1, hCnt2.trans hCnt1,
          hUn2, ?_, ?_, ?_⟩
        · rcases hNow2 with hEq | hEq
          · rw [hEq]
            rw [hEffClamp] at hNow1
            by_cases hle : eff.val ≤ s0.host.now.val
            · exact Or.inl (UScalar.eq_of_val_eq (by omega))
            · exact Or.inr (UScalar.eq_of_val_eq (by omega))
          · exact Or.inr hEq
        · intro j hj hAct
          have hj4 : j < 4 := by simpa using hj
          have hStep2 := hAct2 j hj hAct
          have hAct1 : (s1.reasm.slots.val[j]'(by simp; omega)).phase.isActive = true := by
            rw [← hStep2]; exact hAct
          have hNe : j ≠ k.val := by
            intro hEq
            have hFree := (hSl1 j hj4).1 hEq
            rw [hFree] at hAct1; cases hAct1
          exact hStep2.trans ((hSl1 j hj4).2 hNe)
        · right
          intro hCntLe4
          rcases hEarl2 with ⟨hEq, hSlEq⟩ | hMin
          · rw [hEq, hSlEq, hCnt2]; exact hEarl1 hCntLe4
          · exact hMin (hCnt1 ▸ hCntLe4)
        · intro hFl hEnt hWf hHd
          obtain ⟨hWf1, hHead1⟩ := hHd1 hFl hEnt hWf hHd
          exact hHd2 (hFr1.pmtu6Floor hFl) hEnt hWf1 hHead1
  unfold Ip.expire at hRun
  rw [Machines.call_time_eq, hEffClamp, bind_ok] at hRun
  obtain ⟨⟨hH, t, t1, i, i1, i2, i3, i4, o, i5⟩, hL, hOk⟩ := Library.bind_ok_inv hRun
  simp only [uncurry_apply_pair, ok.injEq] at hOk
  have hL' : Ip.expire_loop (ipMem R MB) s eff 0#usize =
      ok (s'.host, s'.reasm.memory, s'.reasm.slots, s'.reasm.count, s'.reasm.data_max,
        s'.reasm.holding, s'.reasm.earliest, s'.deferred_at, s'.retry, s'.failed_v6) := by
    rw [← hOk]; exact hL
  obtain ⟨hFr, hNow, hDef, hRet, hCnt, hUn, hAct, hEarl, hHd⟩ :=
    hLoop s.reasm.count.val s 0#usize (by simp) (fun j hj => by simp at hj) hL'
  have hUn' : ∀ (j : Usize), j.val < s'.reasm.count.val →
      reasm.Reassembly.expired (ipMem R MB) s'.reasm j (Machines.callNow eff) = ok false := by
    rw [hEffClamp]; exact hUn
  exact ⟨hFr, hNow, hDef, hRet, hCnt, hUn', hAct, hEarl, ip_expire_fixed_of_unexpired hUn', hHd⟩

/-- Minimal native reassembly slot-deadline consistency on `ipMem R MB`
(implied by `IpInv.reasm`), sufficient to upgrade `Ip.expire` into
`IpPrepareQuietAt.reassemblyFuture`. -/
structure ReasmSlotsConsistent (r : StackReasm R MB) : Prop where
  countLe : r.count.val ≤ 4
  earliestEq : r.earliest.val = IpLayerReassemble.minWake (r.slots.val.take r.count.val)
  slotDeadlines : ∀ (j : Nat), j < r.count.val → ∀ (hlen : j < r.slots.val.length),
    (r.slots.val[j]'hlen).phase.isActive = true →
    (r.slots.val[j]'hlen).deadline.val =
      min U64.max ((r.slots.val[j]'hlen).first.val + (r.slots.val[j]'hlen).timeout_ms.val)

/-- `IpLayerReassemble.ReasmInv` supplies `ReasmSlotsConsistent`. -/
theorem reasmSlotsConsistent_of_reasmInv
    {cfg : FictionetSpec.Ip.Host.HostConfig} {r : StackReasm R MB}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (hInv : IpLayerReassemble.ReasmInv (ipMem R MB) cfg r qr) :
    ReasmSlotsConsistent r := by
  obtain ⟨ss, bs, hSl⟩ := hInv.wf.memSlices
  have hSs : ss = r.slots.to_slice := (Library.ok_inj hSl.slots_ref).symm
  have hCntLe : r.count.val ≤ 4 := by
    have hC := hSl.count_le; rw [hSs] at hC; simpa [Slice.length, Array.to_slice] using hC
  obtain ⟨hEarl, hAct, _⟩ := hInv.matchSlices ss bs hSl.slots_ref hSl.memory_ref
  rw [hSs] at hEarl hAct
  refine ⟨hCntLe, by simpa [Array.to_slice] using hEarl, fun j hj hlen hIsAct => ?_⟩
  obtain ⟨q, _, hMatch⟩ := hAct j hj (by simpa [Array.to_slice] using hlen)
    (by simpa [Array.to_slice] using hIsAct)
  have hD := hMatch.deadlineEq
  have hF := hMatch.firstEq
  have hT := hMatch.timeoutEq
  simp only [Array.to_slice, Slice.from_val] at hD hF hT
  rw [hT, ← hF] at hD
  exact hD

/-- `Ip.expire` reads its clock through `call_time`. -/
theorem ip_expire_callNow (ip : StackIpState R MB) (now : U64) :
    Ip.expire (ipMem R MB) ip now = Ip.expire (ipMem R MB) ip (Machines.callNow now) := by
  unfold Ip.expire
  simp only [Machines.call_time_eq, Machines.callNow_callNow]

/-- The end of the overdue reassemblies leaves the others as they are. -/
theorem ip_expire_slots {ip next : StackIpState R MB} {now : U64} (slots : ReasmSlotsConsistent ip.reasm)
    (ran : Ip.expire (ipMem R MB) ip now = ok next) :
    ReasmSlotsConsistent next.reasm ∧ ∀ tick : U64, tick < ip.reasm.earliest → tick < next.reasm.earliest := by
  rw [ip_expire_callNow] at ran
  obtain ⟨_, _, _, _, count, _, kept, first, _⟩ := ip_expire_post (entries := ip.host.pmtu6.to_slice)
    (by rw [Machines.callNow_val, U64.max_eq]; omega) ran
  have least : next.reasm.earliest.val = IpLayerReassemble.minWake (next.reasm.slots.val.take next.reasm.count.val) := by
    rcases first with ⟨same, table⟩ | least
    · rw [same, table, count]; exact slots.earliestEq
    · exact least slots.countLe
  refine ⟨⟨count ▸ slots.countLe, least, fun j here len active => ?_⟩, fun tick before => ?_⟩
  · have same := kept j len active
    rw [same] at active ⊢
    exact slots.slotDeadlines j (count ▸ here) _ active
  · change tick.val < _
    change tick.val < _ at before
    rw [least]
    refine Nat.lt_of_lt_of_le (slots.earliestEq ▸ before) (IpLayerTop.first_deadline_of_kept fun slot here active => ?_)
    obtain ⟨j, bound, rfl⟩ := List.getElem_of_mem here
    rw [List.length_take] at bound
    rw [List.getElem_take] at active ⊢
    rw [kept j (by omega) active, ← count]
    exact List.mem_take_iff_getElem.mpr ⟨j, by simpa using bound, rfl⟩

/-- Under `ReasmSlotsConsistent` and `eff < U64.max - 1`, `Ip.expire` leaves
`s'.reasm.earliest` strictly above `eff`. -/
theorem ip_expire_earliest_gt
    {s s' : StackIpState R MB} {eff : U64}
    (hCons : ReasmSlotsConsistent s.reasm)
    (hEffLt : eff.val < U64.max - 1)
    (hRun : Ip.expire (ipMem R MB) s eff = ok s') :
    eff < s'.reasm.earliest := by
  have hMaxPos : 0 < U64.max := by rw [U64.max_eq]; omega
  obtain ⟨_, _, _, _, hCnt, hUn, hAct, hEarl, _, _⟩ :=
    ip_expire_post (entries := s.host.pmtu6.to_slice) (by omega) hRun
  have hCntLe4 : s'.reasm.count.val ≤ 4 := by rw [hCnt]; exact hCons.countLe
  have hEarlVal : s'.reasm.earliest.val = IpLayerReassemble.minWake (s'.reasm.slots.val.take s'.reasm.count.val) := by
    rcases hEarl with ⟨hE, hSl⟩ | hMin
    · rw [hE, hSl, hCnt]; exact hCons.earliestEq
    · exact hMin hCons.countLe
  have hMinGt : ∀ (l : List reasm.Slot) (acc : Nat),
      eff.val < acc →
      (∀ sl ∈ l, sl.phase.isActive = true → eff.val < IpLayerReassemble.slotWake sl.deadline) →
      eff.val < IpLayerReassemble.minWake l acc := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons sl rest ih =>
      intro acc h hAll
      unfold IpLayerReassemble.minWake; simp only [List.foldl_cons]
      apply ih
      · split_ifs with hc
        · exact hAll sl List.mem_cons_self (Bool.and_eq_true _ _ |>.mp hc).1
        · exact h
      · intro sl' hsl'; exact hAll sl' (List.mem_cons_of_mem _ hsl')
  show eff.val < s'.reasm.earliest.val
  rw [hEarlVal]
  apply hMinGt _ U64.max (by omega)
  intro sl hsl hIsAct
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
  rw [List.length_take] at hj
  have hjCnt : j < s'.reasm.count.val := by omega
  have hjLen : j < s'.reasm.slots.val.length := by simp; omega
  rw [List.getElem_take] at hIsAct ⊢
  have hSame := hAct j hjLen hIsAct
  have hDl := hCons.slotDeadlines j (by rw [← hCnt]; exact hjCnt) (by simpa using hjLen)
    (by rw [← hSame]; exact hIsAct)
  rw [← hSame] at hDl
  let ju : Usize := UScalar.ofNat j (by scalar_tac)
  have hUnj := hUn ju (by simp [ju]; omega)
  rw [Machines.callNow_of_lt (by omega)] at hUnj
  unfold reasm.Reassembly.expired at hUnj
  change (do let ss ← ok s'.reasm.slots.to_slice; _) = ok false at hUnj
  rw [bind_ok] at hUnj
  obtain ⟨slj, hIdx, hUnj⟩ := Library.bind_ok_inv hUnj
  obtain ⟨slj', hIdxOk, hSljEq⟩ := Library.ok_of_spec
    (Slice.index_usize_spec s'.reasm.slots.to_slice ju
      (by simp [Slice.length, Array.to_slice, ju]; omega))
  cases Library.ok_inj (hIdx.symm.trans hIdxOk)
  have hSljVal : slj = s'.reasm.slots.val[j]'hjLen := by simpa [Array.to_slice, ju] using hSljEq
  rw [hSljVal] at hUnj
  have hUnj' : (if (true && decide ((s'.reasm.slots.val[j]'hjLen).first ≤ eff)) = true then do
        let i ← eff - (s'.reasm.slots.val[j]'hjLen).first
        ok (decide (i ≥ (s'.reasm.slots.val[j]'hjLen).timeout_ms))
      else ok false) = ok false := by
    cases hp : (s'.reasm.slots.val[j]'hjLen).phase
    · simp only [reasm.Phase.isActive, hp] at hIsAct; cases hIsAct
    · rw [hp] at hUnj; simpa only [bind_ok] using hUnj
    · rw [hp] at hUnj; simpa only [bind_ok] using hUnj
    · simp only [reasm.Phase.isActive, hp] at hIsAct; cases hIsAct
  have hNotExp : eff.val < (s'.reasm.slots.val[j]'hjLen).first.val + (s'.reasm.slots.val[j]'hjLen).timeout_ms.val := by
    by_cases hLe : (s'.reasm.slots.val[j]'hjLen).first ≤ eff
    · simp only [Bool.true_and, decide_eq_true hLe, ↓reduceIte] at hUnj'
      obtain ⟨diff, hSub, hGe⟩ := Library.bind_ok_inv hUnj'
      obtain ⟨z, hZ, hSubVal⟩ := Library.ok_of_spec
        (U64.sub_spec (x := eff) (y := (s'.reasm.slots.val[j]'hjLen).first) hLe)
      cases Library.ok_inj (hSub.symm.trans hZ)
      have hFalse := Library.ok_inj hGe
      have hNotGe : ¬ diff.val ≥ (s'.reasm.slots.val[j]'hjLen).timeout_ms.val := by
        intro h; have : decide (diff ≥ (s'.reasm.slots.val[j]'hjLen).timeout_ms) = true := decide_eq_true h
        simp_all
      omega
    · have : eff.val < (s'.reasm.slots.val[j]'hjLen).first.val := Nat.lt_of_not_ge hLe
      omega
  unfold IpLayerReassemble.slotWake
  split_ifs with hM
  · omega
  · rw [hDl]; omega

end ExpireLeaves

#print axioms end_slot_keeps_frame_and_head
#print axioms ip_expire_fixed_of_unexpired
#print axioms ip_expire_post
#print axioms reasmSlotsConsistent_of_reasmInv
#print axioms ip_expire_earliest_gt
#print axioms ip_expire_slots

end StackGlue.Poll

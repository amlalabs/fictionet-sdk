import IpLayer.Lemmas.Expire

/-! # `Ip.prepare`: the owed queue settled, then reassembly expiry

This file: `prepare_want_wake_spec`, `prepare_settle_part`, `prepare_expire_part`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerExpire

theorem prepare_want_wake_spec (ww now hnow : U64) :
    ∃ ww1 : U64,
      (if ww != core.num.U64.MAX then do
        let eff ← if now > hnow then ok now else ok hnow
        if ww = 0#u64 then do
          let i1 ← core.num.U64.MAX - 1#u64
          if eff < i1 then eff + 1#u64 else ok i1
        else if ww <= eff then ok core.num.U64.MAX else ok ww
      else ok ww) = ok ww1 ∧
      ww1 ≠ 0#u64 ∧
      ((ww = 0#u64 ∨ (ww ≠ core.num.U64.MAX ∧ max now.val hnow.val < ww.val)) → ww1 ≠ core.num.U64.MAX) ∧
      wantWeight ww1 ≤ wantWeight ww ∧
      (max now.val hnow.val < U64.max - 1 → max now.val hnow.val < ww1.val) ∧
      (ww ≠ 0#u64 → ww ≠ core.num.U64.MAX → ww.val ≤ max now.val hnow.val →
        ww1 = core.num.U64.MAX) := by
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have hmax_ge : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
  have hmax_ne0 : core.num.U64.MAX ≠ 0#u64 := by decide
  by_cases hne : (ww != core.num.U64.MAX) = true
  · have hww_ne_max : ww ≠ core.num.U64.MAX := by
      intro h; simp [h] at hne
    simp only [hne, ↓reduceIte]
    let eff : U64 := if now > hnow then now else hnow
    have heff_ok : (if now > hnow then ok now else ok hnow) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    have heff_val : eff.val = max now.val hnow.val := by
      dsimp only [eff]; split_ifs <;> scalar_tac
    rw [heff_ok, bind_ok]
    by_cases hz : ww = 0#u64
    · subst hz
      simp only [↓reduceIte]
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by decide))
      have hi1_val : i1.val = U64.max - 1 := by
        have h1v : (1#u64 : U64).val = 1 := rfl
        rw [hi1v.1, hmax64, h1v]
      rw [hi1, bind_ok]
      by_cases hlt : eff < i1
      · simp only [hlt, ↓reduceIte]
        obtain ⟨ww1, hww1, hww1v⟩ := ok_of_spec
          (U64.add_spec (x := eff) (y := 1#u64) (by scalar_tac))
        have hww1_val : ww1.val = eff.val + 1 := by
          have h1v : (1#u64 : U64).val = 1 := rfl
          rw [hww1v, h1v]
        refine ⟨ww1, hww1, ?_, ?_, ?_, ?_, fun h => absurd rfl h⟩
        · intro h0; have : ww1.val = 0 := by rw [h0]; rfl
          omega
        · intro _ hm; have : ww1.val = U64.max := by rw [hm, hmax64]
          have : eff.val < i1.val := hlt
          omega
        · unfold wantWeight; simp only [↓reduceIte]; split_ifs <;> omega
        · intro _; omega
      · simp only [hlt, ↓reduceIte]
        refine ⟨i1, rfl, ?_, ?_, ?_, ?_, fun h => absurd rfl h⟩
        · intro h0; have : i1.val = 0 := by rw [h0]; rfl
          omega
        · intro _ hm; have : i1.val = U64.max := by rw [hm, hmax64]
          omega
        · unfold wantWeight; simp only [↓reduceIte]; split_ifs <;> omega
        · intro hltm; exfalso; apply hlt; show eff.val < i1.val; omega
    · simp only [hz, ↓reduceIte]
      by_cases hle : ww <= eff
      · simp only [hle, ↓reduceIte]
        refine ⟨core.num.U64.MAX, rfl, hmax_ne0,
          fun h => h.elim False.elim (fun ⟨_, hlt⟩ => by
            have hle' : ww.val ≤ eff.val := hle
            omega), ?_, ?_, fun _ _ _ => rfl⟩
        · unfold wantWeight; simp [hz, hww_ne_max, hmax_ne0]
        · intro hltm; rw [hmax64]; omega
      · simp only [hle, ↓reduceIte]
        refine ⟨ww, rfl, hz, fun _ => hww_ne_max, le_refl _, ?_, ?_⟩
        · intro _; rw [← heff_val]; scalar_tac
        · intro _ _ hlem; exfalso; apply hle; rw [← heff_val] at hlem; scalar_tac
  · have hww_max : ww = core.num.U64.MAX := by
      have h1 : (ww != core.num.U64.MAX) = false := Bool.eq_false_iff.mpr hne
      exact of_decide_eq_true (by simpa [bne] using h1)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨ww, rfl, by rw [hww_max]; exact hmax_ne0,
      fun h => h.elim (fun h0 => by rw [hww_max] at h0; exact absurd h0 hmax_ne0) (fun ⟨hne', _⟩ => absurd hww_max hne'),
      le_refl _, fun hltm => by rw [hww_max, hmax64]; omega, fun _ h => absurd hww_max h⟩

/-- The settle part of `Ip.prepare` from the host `h0` (in `s`) and the records
`q`: when anything is owed, `Host.settle_owed` drops `ds`, exactly the longest
outgrown prefix of the queue (`outTooBig` at `max now h0.now`), and the head
left fits its path; with nothing owed, nothing changes. -/
theorem prepare_settle_part {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (h0 : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (hinv0 : IpInv mem c e4 e6 g4 g6 { s with host := h0 } q) :
    ∃ (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q1 : Whole.State) (ds : List StackBoundary.Frame),
      (if h0.icmp.len != 0#usize then Host.settle_owed mem h0 now else ok h0) = ok h1 ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h1 } q1 ∧
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) h0.now.val))) q1 ∧
      q1 = { q with owed := q1.owed } ∧
      q1.owed = q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths) ∧
      h1.want_wake = h0.want_wake ∧
      h1.icmp.count = h0.icmp.count ∧
      h1.icmp.len.val + ds.length = h0.icmp.len.val ∧
      (ds = [] → h1.now = h0.now) ∧
      (ds ≠ [] → h1.now.val = max (min now.val (U64.max - 1)) h0.now.val) ∧
      (∀ f rest, q1.owed = f :: rest →
        decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
          f.bytes.length ≤ min (q1.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
              (q1.paths.sendLimit (q1.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))) := by
  by_cases hz : (h0.icmp.len != 0#usize) = true
  · obtain ⟨i', n', q1, ds, hsettle, hft, hnnil, hncons, hinv1⟩ :=
      IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 { s with host := h0 } q now
        (max (min now.val (U64.max - 1)) h0.now.val) hinv0
    exact ⟨{ h0 with icmp := i', now := n' }, q1, ds, by simp only [hz, ↓reduceIte]; exact hsettle,
      hinv1, hft.runs, hft.stateEq, hft.rest, rfl, hft.count, hft.len, hnnil, hncons, hft.fits⟩
  · have hz0 : h0.icmp.len.val = 0 := by
      have h1 : (h0.icmp.len != 0#usize) = false := Bool.eq_false_iff.mpr hz
      have h2 : h0.icmp.len = 0#usize := of_decide_eq_true (by simpa [bne] using h1)
      rw [h2]; rfl
    have hq : q.owed = [] := by
      have := hinv0.owed.2.2.2.2.2.1
      exact List.eq_nil_of_length_eq_zero (by change q.owed.length = h0.icmp.len.val at this; omega)
    exact ⟨h0, q, [], by simp only [hz, Bool.false_eq_true, ↓reduceIte], hinv0, .nil rfl, rfl,
      by rw [hq]; rfl, rfl, rfl, by simp, fun _ => rfl, fun h => absurd rfl h,
      fun f rest h => by rw [hq] at h; cases h⟩

/-- The expiry part of `Ip.prepare` from `s1` and the records `q1`: when the
queue has room and a reassembly deadline is due at `max now s1.host.now`,
`Ip.expire` runs (`es`, at that time); otherwise nothing changes. -/
theorem prepare_expire_part {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q1 : Whole.State) (now : U64)
    (hinv1 : IpInv mem c e4 e6 g4 g6 s1 q1)
    (hinv6_1 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm)
    (hunfq : ∀ e ∈ q1.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hlt : max now.val s1.host.now.val < U64.max) :
    ∃ s2 q2, ∃ es : List Whole.Ev,
      (if s1.reasm.earliest != core.num.U64.MAX then do
          let eff ← if now > s1.host.now then ok now else ok s1.host.now
          let i2 ← reasm.Reassembly.wake mem s1.reasm
          if i2 <= eff then Ip.expire mem s1 eff
          else ok s1
        else ok s1) = ok s2 ∧
      IpInv mem c e4 e6 g4 g6 s2 q2 ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q2.reasm ∧
      s2.host.want_wake = s1.host.want_wake ∧
      s2.host.icmp.count = s1.host.icmp.count ∧
      (es = [] → s2.host.now = s1.host.now) ∧
      (es ≠ [] → s2.host.now.val = max now.val s1.host.now.val) ∧
      activeSlots mem s2 + es.length = activeSlots mem s1 ∧
      s2.host.icmp.len.val ≤ s1.host.icmp.len.val + es.length ∧
      (∀ kr ∈ q2.reasm, kr ∈ q1.reasm) ∧
      (max now.val s1.host.now.val < U64.max - 1 →
        max now.val s1.host.now.val < s2.reasm.earliest.val) ∧
      (s1.reasm.earliest.val ≤ max now.val s1.host.now.val →
        max now.val s1.host.now.val < U64.max →
        (∀ kr ∈ q1.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
        activeSlots mem s2 < activeSlots mem s1) ∧
      Machines.Rfc.Runs (· = q1) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q2 ∧
      (∀ e ∈ es,
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some (max now.val s1.host.now.val)) ∧
      (∀ kr ∈ q2.reasm, max now.val s1.host.now.val < kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1) ∧
      Grows q1 q2 := by
  by_cases hne : (s1.reasm.earliest != core.num.U64.MAX) = true
  · simp only [hne, ↓reduceIte]
    let eff : U64 := if now > s1.host.now then now else s1.host.now
    have heff_ok : (if now > s1.host.now then ok now else ok s1.host.now) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    have heff_val : eff.val = max now.val s1.host.now.val := by
      dsimp only [eff]; split_ifs <;> scalar_tac
    have hrw : reasm.Reassembly.wake mem s1.reasm = ok s1.reasm.earliest := rfl
    rw [heff_ok, bind_ok, hrw, bind_ok]
    by_cases hdue : s1.reasm.earliest <= eff
    · simp only [hdue, ↓reduceIte]
      obtain ⟨s2, q2, es, hexp, hinv2, hinv6_2, hww2, hcnt2, hnil2, hcons2, hact2, hlen2,
        hsub2, hearl2, hprog2, hruns2, hio2, hndue2, hgrow2⟩ :=
        ip_expire_spec mem c e4 e6 g4 g6 s1 q1 eff hinv1 hinv6_1 hunfq (by omega) (by rw [heff_val]; exact hlt)
      exact ⟨s2, q2, es, hexp, hinv2, hinv6_2, hww2, hcnt2,
        fun h => by rw [hnil2 h], fun h => by rw [hcons2 h, heff_val],
        hact2, hlen2, hsub2,
        fun hlt => by rw [← heff_val] at hlt ⊢; exact hearl2 hlt,
        fun hle hlt hdl => hprog2 (by rw [heff_val]; exact hle) (by rw [heff_val]; exact hlt) hdl,
        hruns2, (fun e he => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := hio2 e he
          exact ⟨h1, h2, h3, h4, by rw [← heff_val]; exact h5⟩),
        (fun kr hkr => by rw [← heff_val]; exact hndue2 kr hkr), hgrow2⟩
    · have hlt_e : eff.val < s1.reasm.earliest.val := by
        have : ¬ s1.reasm.earliest.val ≤ eff.val := fun h => hdue (by scalar_tac)
        omega
      exact ⟨s1, q1, [], by simp [hdue], hinv1, hinv6_1, rfl, rfl,
        fun _ => rfl, fun h => absurd rfl h, by simp, by omega, fun _ hm => hm,
        fun _ => by rw [← heff_val]; exact hlt_e,
        fun hle _ _ => absurd (by rw [← heff_val] at hle; scalar_tac : s1.reasm.earliest <= eff) hdue,
        .nil rfl, (fun _ h => nomatch h),
        (fun kr hkr => by
          obtain ⟨hle, _⟩ := earliest_le_first_timeout mem c e4 e6 g4 g6 s1 q1 hinv1 kr hkr
          rw [← heff_val]; omega), grows_refl q1⟩
  · have hemax : s1.reasm.earliest = core.num.U64.MAX := by
      have h1 : (s1.reasm.earliest != core.num.U64.MAX) = false := Bool.eq_false_iff.mpr hne
      exact of_decide_eq_true (by simpa [bne] using h1)
    have hemax_v : s1.reasm.earliest.val = U64.max := by
      rw [hemax]; simp [U64.max, U64.numBits]; rfl
    exact ⟨s1, q1, [], by simp [hne], hinv1, hinv6_1, rfl, rfl,
      fun _ => rfl, fun h => absurd rfl h, by simp, by omega, fun _ hm => hm,
      fun hlt => by rw [hemax_v]; omega,
      fun hle hlt _ => by omega,
      .nil rfl, (fun _ h => nomatch h),
      (fun kr hkr => by
        obtain ⟨_, hlt⟩ := earliest_le_first_timeout mem c e4 e6 g4 g6 s1 q1 hinv1 kr hkr
        omega), grows_refl q1⟩

end IpLayerExpire

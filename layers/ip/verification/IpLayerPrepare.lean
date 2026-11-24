import IpLayerExpire

/-! # `Ip.prepare`: reassembly expiry, then the owed queue settled

`Ip.prepare` first expires the reassembly slots that are due (when the owed
ICMP queue has room), then, when anything is owed, settles the queue
(`Host.settle_owed`: the outgrown head messages are dropped, each an
`outTooBig`) and answers the header of the first message left.

* `ip_prepare_spec`: the two parts, each with its own state, records and
  events: the expiry part (`s1`, `q1`, `es`) with `activeSlots` progress, the
  `want_wake` transition and `Grows` (expiry only owes more), and the settle
  part (`s2`, `q2`, `ds`) with the answer and the fit `emit` needs. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerExpire

private theorem prepare_want_wake_spec (ww now hnow : U64) :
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

/-- `Ip.prepare` from `s` and the records `q` at `now`. The expiry part leaves
`s1` and the records `q1` after the expiry events `es`: `activeSlots` progress,
the `want_wake` transition, the `icmp.len` bound, `ReasmV6Inv`, and `Grows`.
The settle part leaves `s2` (the state `prepare` answers with) and `q2` after
the drops `ds` (`outTooBig` at `max now s.host.now`): exactly the longest
outgrown prefix of `q1.owed`, the clock ticked when any was dropped, and the
answer `o`, the header of the first message left, which fits its path. -/
theorem ip_prepare_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm) :
    ∃ o s1 q1, ∃ es : List Whole.Ev, ∃ s2 q2, ∃ ds : List StackBoundary.Frame,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s2) ∧
      -- The expiry part.
      IpInv mem c e4 e6 g4 g6 s1 q1 ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
      s1.host.want_wake ≠ 0#u64 ∧
      ((s.host.want_wake = 0#u64 ∨
        (s.host.want_wake ≠ core.num.U64.MAX ∧ max now.val s.host.now.val < s.host.want_wake.val)) →
        s1.host.want_wake ≠ core.num.U64.MAX) ∧
      wantWeight s1.host.want_wake ≤ wantWeight s.host.want_wake ∧
      (max now.val s.host.now.val < U64.max - 1 → max now.val s.host.now.val < s1.host.want_wake.val) ∧
      (s.host.want_wake ≠ 0#u64 → s.host.want_wake ≠ core.num.U64.MAX →
        s.host.want_wake.val ≤ max now.val s.host.now.val →
        s1.host.want_wake = core.num.U64.MAX) ∧
      s1.host.icmp.count = s.host.icmp.count ∧
      (es = [] → s1.host.now = s.host.now) ∧
      (es ≠ [] → s1.host.now.val = max now.val s.host.now.val) ∧
      activeSlots mem s1 + es.length = activeSlots mem s ∧
      s1.host.icmp.len.val ≤ s.host.icmp.len.val + es.length ∧
      (∀ kr ∈ q1.reasm, kr ∈ q.reasm) ∧
      (s1.host.icmp.len.val < s1.host.icmp.count.val → max now.val s.host.now.val < U64.max - 1 →
        max now.val s.host.now.val < s1.reasm.earliest.val) ∧
      (s.reasm.earliest.val ≤ max now.val s.host.now.val →
        max now.val s.host.now.val < U64.max →
        s.host.icmp.len.val < s.host.icmp.count.val →
        (∀ kr ∈ q.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
        activeSlots mem s1 < activeSlots mem s) ∧
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1 ∧
      (∀ e ∈ es,
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some (max now.val s.host.now.val)) ∧
      Grows q q1 ∧
      -- The settle part.
      Machines.Rfc.Runs (· = q1) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (ds.map (Whole.Ev.outTooBig (max now.val s.host.now.val))) q2 ∧
      q2 = { q1 with owed := q2.owed } ∧
      q2.owed = q1.owed.dropWhile (IpLayerFrontFitting.outgrown (hostOf c e4 e6 g4 g6) q1.paths) ∧
      IpInv mem c e4 e6 g4 g6 s2 q2 ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q2.reasm ∧
      s2.reasm = s1.reasm ∧
      s2.host.want_wake = s1.host.want_wake ∧
      s2.host.icmp.count = s1.host.icmp.count ∧
      (ds = [] → s2.host.now = s1.host.now) ∧
      (ds ≠ [] → s2.host.now.val = max now.val s.host.now.val) ∧
      s2.host.icmp.len.val + ds.length = s1.host.icmp.len.val ∧
      (q2.owed = [] → o = none) ∧
      (o = none → q2.owed = []) ∧
      (∀ f rest, q2.owed = f :: rest →
        ∃ hd, o = some hd ∧ hd.len.val = f.bytes.length ∧ hd.len.val ≤ c.mtu.val ∧
          addrOf hd.requested.next_hop = f.nextHop ∧
          hd.requested.bytes.val = f.bytes.length ∧
          hd.requested.tos.val = f.tos ∧ hd.least.val = 0 ∧
          (decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
            f.bytes.length ≤ q2.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 f.bytes))) := by
  obtain ⟨ww1, hww_step, hww1_ne0, hww1_arm, hww1_wt, hww1_gt, hww1_clr⟩ :=
    prepare_want_wake_spec s.host.want_wake now s.host.now
  let h0 : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with want_wake := ww1 }
  let s0 : Ip M A4 A6 R4 R6 Sl Re Ms Mb := { s with host := h0 }
  have hinv0 : IpInv mem c e4 e6 g4 g6 s0 q :=
    { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk, pmax := hinv.pmax,
      addr4 := hinv.addr4, addr6 := hinv.addr6, groups4 := hinv.groups4, groups6 := hinv.groups6,
      last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
      reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok, owed := hinv.owed,
      icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize, owedOk := hinv.owedOk,
      limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
      sent4Atomic := hinv.sent4Atomic, noIpsec := hinv.noIpsec, heldNone := hinv.heldNone, defaults := hinv.defaults, pmtu := hinv.pmtu }
  have hr46z : (s.host.routes4_len ||| s.host.routes6_len) = 0#usize := by
    rw [hinv.defaults.2.1, hinv.defaults.2.2]; decide
  have hprep_body :
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      (do
        let self1 ←
          if s.reasm.earliest != core.num.U64.MAX then
            if h0.icmp.len < h0.icmp.count then do
              let eff ← if now > h0.now then ok now else ok h0.now
              let i1 ← reasm.Reassembly.wake mem s.reasm
              if i1 <= eff then Ip.expire mem s0 eff
              else ok s0
            else ok s0
          else ok s0
        if self1.host.icmp.len = 0#usize then ok (none, self1)
        else do
          let (o, h1) ← Host.settle_owed mem self1.host now
          ok (o, { self1 with host := h1 })) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [hww_step, bind_ok]
    simp only [lift, hr46z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, h0, s0]
  have hact_s0 : activeSlots mem s0 = activeSlots mem s := rfl
  obtain ⟨s1, q1, es, hself1, hinv1, hinv6_1, hww1, hcnt1, hnow_nil, hnow_cons,
    hact1, hlen1, hsub1, hearliest1, hprog1, hruns1, hio1, hgrow1⟩ :
      ∃ s1 q1 es,
        (if s.reasm.earliest != core.num.U64.MAX then
          if h0.icmp.len < h0.icmp.count then do
            let eff ← if now > h0.now then ok now else ok h0.now
            let i1 ← reasm.Reassembly.wake mem s.reasm
            if i1 <= eff then Ip.expire mem s0 eff
            else ok s0
          else ok s0
        else ok s0) = ok s1 ∧
        IpInv mem c e4 e6 g4 g6 s1 q1 ∧
        ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
        s1.host.want_wake = ww1 ∧
        s1.host.icmp.count = s.host.icmp.count ∧
        (es = [] → s1.host.now = s.host.now) ∧
        (es ≠ [] → s1.host.now.val = max now.val s.host.now.val) ∧
        activeSlots mem s1 + es.length = activeSlots mem s ∧
        s1.host.icmp.len.val ≤ s.host.icmp.len.val + es.length ∧
        (∀ kr ∈ q1.reasm, kr ∈ q.reasm) ∧
        (s1.host.icmp.len.val < s1.host.icmp.count.val →
          max now.val s.host.now.val < U64.max - 1 →
          max now.val s.host.now.val < s1.reasm.earliest.val) ∧
        (s.reasm.earliest.val ≤ max now.val s.host.now.val →
          max now.val s.host.now.val < U64.max →
          s.host.icmp.len.val < s.host.icmp.count.val →
          (∀ kr ∈ q.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
          activeSlots mem s1 < activeSlots mem s) ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1 ∧
        (∀ e ∈ es,
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some (max now.val s.host.now.val)) ∧
        Grows q q1 := by
    by_cases hne : (s.reasm.earliest != core.num.U64.MAX) = true
    · simp only [hne, ↓reduceIte]
      by_cases hroom : h0.icmp.len < h0.icmp.count
      · simp only [hroom, ↓reduceIte]
        let eff : U64 := if now > h0.now then now else h0.now
        have heff_ok : (if now > h0.now then ok now else ok h0.now) = ok eff := by
          dsimp only [eff]; split_ifs <;> rfl
        have heff_val : eff.val = max now.val s.host.now.val := by
          dsimp only [eff, h0]; split_ifs <;> scalar_tac
        have hrw : reasm.Reassembly.wake mem s.reasm = ok s.reasm.earliest := rfl
        rw [heff_ok, bind_ok, hrw, bind_ok]
        by_cases hdue : s.reasm.earliest <= eff
        · simp only [hdue, ↓reduceIte]
          obtain ⟨s1, q1, es, hexp, hinv1, hinv6_1, hww1, hcnt1, hnil1, hcons1, hact1, hlen1,
            hsub1, hearl1, hprog1, hruns1, hio1, hgrow1⟩ :=
            ip_expire_spec mem c e4 e6 g4 g6 s0 q eff hinv0 hinv6 (by change s.host.now.val ≤ eff.val; omega)
          exact ⟨s1, q1, es, hexp, hinv1, hinv6_1, hww1, hcnt1,
            fun h => by rw [hnil1 h], fun h => by rw [hcons1 h, heff_val],
            hact1, hlen1, hsub1,
            fun hrm hlt => by rw [← heff_val] at hlt ⊢; exact hearl1 hrm hlt,
            fun hle hlt hrm hdl => hprog1 hrm (by rw [heff_val]; exact hle) (by rw [heff_val]; exact hlt) hdl,
            hruns1, fun e he => by
              obtain ⟨h1, h2, h3, h4, h5⟩ := hio1 e he
              exact ⟨h1, h2, h3, h4, by rw [← heff_val]; exact h5⟩, hgrow1⟩
        · exact ⟨s0, q, [], by simp [hdue], hinv0, hinv6, rfl, rfl,
            fun _ => rfl, fun h => absurd rfl h, by simp [hact_s0], by dsimp only [s0, h0]; omega, fun _ hm => hm,
            fun _ _ => by show max now.val s.host.now.val < s.reasm.earliest.val; rw [← heff_val]; scalar_tac,
            fun hle _ _ _ => absurd (by rw [← heff_val] at hle; scalar_tac : s.reasm.earliest <= eff) hdue,
            .nil rfl, (fun _ h => nomatch h), grows_refl q⟩
      · exact ⟨s0, q, [], by simp [hroom], hinv0, hinv6, rfl, rfl,
          fun _ => rfl, fun h => absurd rfl h, by simp [hact_s0], by dsimp only [s0, h0]; omega, fun _ hm => hm,
          fun hlt _ => absurd hlt (by show ¬ s0.host.icmp.len.val < s0.host.icmp.count.val; scalar_tac),
          fun _ _ hrm _ => absurd (by show h0.icmp.len < h0.icmp.count; scalar_tac) hroom,
          .nil rfl, (fun _ h => nomatch h), grows_refl q⟩
    · have hemax : s.reasm.earliest = core.num.U64.MAX := by
        have h1 : (s.reasm.earliest != core.num.U64.MAX) = false := Bool.eq_false_iff.mpr hne
        exact of_decide_eq_true (by simpa [bne] using h1)
      have hemax_v : s.reasm.earliest.val = U64.max := by
        rw [hemax]; simp [U64.max, U64.numBits]; rfl
      exact ⟨s0, q, [], by simp [hne], hinv0, hinv6, rfl, rfl,
        fun _ => rfl, fun h => absurd rfl h, by simp [hact_s0], by dsimp only [s0, h0]; omega, fun _ hm => hm,
        fun _ hlt => by show max now.val s.host.now.val < s.reasm.earliest.val; rw [hemax_v]; omega,
        fun hle hlt _ _ => by omega,
        .nil rfl, (fun _ h => nomatch h), grows_refl q⟩
  have hwwf : s1.host.want_wake ≠ 0#u64 ∧
      ((s.host.want_wake = 0#u64 ∨
        (s.host.want_wake ≠ core.num.U64.MAX ∧ max now.val s.host.now.val < s.host.want_wake.val)) →
        s1.host.want_wake ≠ core.num.U64.MAX) ∧
      wantWeight s1.host.want_wake ≤ wantWeight s.host.want_wake ∧
      (max now.val s.host.now.val < U64.max - 1 → max now.val s.host.now.val < s1.host.want_wake.val) ∧
      (s.host.want_wake ≠ 0#u64 → s.host.want_wake ≠ core.num.U64.MAX →
        s.host.want_wake.val ≤ max now.val s.host.now.val →
        s1.host.want_wake = core.num.U64.MAX) := by
    rw [hww1]; exact ⟨hww1_ne0, hww1_arm, hww1_wt, hww1_gt, hww1_clr⟩
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hwwf
  by_cases hz : s1.host.icmp.len = 0#usize
  · -- Nothing owed: no settle, `none`.
    have hq1 : q1.owed = [] := by
      have h1 := hinv1.owed.2.2.2.2.2.1
      have h0 : s1.host.icmp.len.val = 0 := by rw [hz]; rfl
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
        ok (none, s1) := by
      rw [hprep_body, hself1, bind_ok]; simp only [hz, ↓reduceIte]
    refine ⟨none, s1, q1, es, s1, q1, [], hprep, hinv1, hinv6_1, hw1, hw2, hw3, hw4, hw5,
      hcnt1, hnow_nil, hnow_cons, hact1, hlen1, hsub1, hearliest1, hprog1, hruns1, hio1, hgrow1,
      .nil rfl, rfl, by rw [hq1]; rfl, hinv1, hinv6_1, rfl, rfl, rfl, fun _ => rfl, fun h => absurd rfl h,
      by simp, fun _ => rfl, fun _ => hq1, fun f rest h => by rw [hq1] at h; cases h⟩
  · obtain ⟨o, i', n', q2, ds, hsettle, hft, hnnil, hncons, hinv2⟩ :=
      IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 s1 q1 now (max now.val s.host.now.val) hinv1
    have hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
        ok (o, { s1 with host := { s1.host with icmp := i', now := n' } }) := by
      rw [hprep_body, hself1, bind_ok]; simp only [hz, ↓reduceIte, hsettle, bind_ok]
      rfl
    have hs1now : max now.val s1.host.now.val = max now.val s.host.now.val := by
      by_cases he : es = []
      · rw [hnow_nil he]
      · rw [hnow_cons he]; omega
    refine ⟨o, s1, q1, es, _, q2, ds, hprep, hinv1, hinv6_1, hw1, hw2, hw3, hw4, hw5,
      hcnt1, hnow_nil, hnow_cons, hact1, hlen1, hsub1, hearliest1, hprog1, hruns1, hio1, hgrow1,
      hft.runs, hft.stateEq, hft.rest, hinv2, by rw [hft.stateEq]; exact hinv6_1, rfl, rfl, hft.count,
      hnnil, fun h => (hncons h).trans hs1now, hft.len, hft.noneOfNil, hft.nilOfNone, hft.head⟩

end IpLayerExpire

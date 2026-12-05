import IpLayer.Lemmas.V4.Arrive.V4Fragment

/-! # IP layer proofs: V4 Arrive

This file: `step_bind`, `v4_arrive_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- **100% unconditional IPv4 arrival refinement (`v4.arrive`)**:
- Non-ICMP transport packets NEVER bail out on `icmp.len > 0`!
- Only ICMPv4 Echo/Redirect (`v4Protocol = 1`) can bail out when `0 < s.host.icmp.len.val` (Form 2 `controlOnly`).
- Fragments refine `Whole.Step.recv4` (early drops) or `Whole.Step.frag4` (+ optional `dropReasm4`/`completeReasmIcmp4`/`Held` with `V4HeldData`).
- Preserves `s'.host.now.val = max now.val s.host.now.val` whenever a timed event is logged, and `s'.host.now = s.host.now` whenever only untimed events (or bail-out) occur! -/
theorem v4_arrive_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s', v4.arrive mem s now link p = ok (a, s') ∧
      (match a with | .Refused _ => False | _ => True) ∧
      s'.host.limit.last = s.host.limit.last ∧
      ∃ s1 q0 pre, (ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
          IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre) ∧
        IpInv mem c e4 e6 g4 g6 s1 q0 ∧ q0.sent4 = q.sent4 ∧ q0.errors6 = q.errors6 ∧
        ((a = .Done ∧ s' = s1 ∧ v4Protocol (wire p.val) = 1 ∧
           q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths) ≠ []) ∨
         ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 ev q' ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [.input (.ipv4 (wire p.val) (castOf link))] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
         (((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∧ s'.host.now = s1.host.now) ∨
          ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t ∧ s'.host.now.val = t)) ∧
         ((a = .Done ∧ (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
           ((IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6) ∨
            (∃ ev2 q2,
              s'.host.now.val = t ∧
              Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q' ev2 q2 ∧
              (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev2 = [] ∧
              (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev2 = [] ∧
              (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev2 = [] ∧
              (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev2 = [] ∧
              ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = none ∨
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev2 = some t) ∧
              IpInv mem c e4 e6 g4 g6 s' q2 ∧ q2.sent4 = q.sent4 ∧ q2.errors6 = q.errors6))) ∨
          (∃ u u', a = .Up u ∧ (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [u'] ∧
            ReadUp4 u u' ∧
            (∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4) ∧
            IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6) ∨
          (a = .Held ∧ s'.host.now.val = t ∧ (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
            Nonempty (V4HeldData mem c e4 e6 g4 g6 s' q') ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6))) := by
  have htc : t = max (min now.val (U64.max - 1)) s.host.now.val := by omega
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec p)
  cases ot with
  | none =>
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv4 (wire p.val) (castOf link) .none) q :=
      ⟨⟨fun hc => htaken ⟨hc.1.1, hc.1.2.2.2⟩, fun hc => htaken ⟨hc.1.1, hc.1.2.1⟩⟩,
        fun hc => htaken ⟨hc.2.1, hc.2.2.2.2⟩,
        fun hf => absurd ⟨hf.1, hf.2.1⟩ htaken, rfl⟩
    exact ⟨.Done, s, by unfold v4.arrive; rw [hot, bind_ok], trivial, rfl,
      s, q, [], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩), hinv, rfl, rfl, Or.inr ⟨.recv4 (wire p.val) (castOf link) .none, q, hstep, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
        Or.inl ⟨rfl, rfl, Or.inl ⟨hinv, rfl, rfl⟩⟩⟩⟩
  | some h =>
    obtain ⟨hwf, hclean, _, hmean_ex, hhl, htl, htos, hid, _, hmf, hfo, httl, hpr, hsrc, hdst⟩ := htaken
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
        hinv.groups4.1 hinv.groups4.2 (by rw [hinv.cfgEq]; exact hinv.defaults.1) h.source h.destination link)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, hmc⟩ := haddr_iff
    by_cases hac_not : ac = .Not
    · have hna : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := fun ha => hne_not.mpr ha hac_not
      obtain ⟨a, out, run, hstep, result⟩ := unaddressed4_arrive_spec mem s h q c e4 e6 g4 g6
        s4 hs4 hs4le hs4eq hinv.acquiring4 now link p hot (hac_not ▸ hac) hna
      refine ⟨a, s, run, ?_, rfl, s, q, [], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩),
        hinv, rfl, rfl, Or.inr ⟨.recv4 (wire p.val) (castOf link) out, q, hstep, rfl, rfl, rfl,
          Or.inl ⟨rfl, rfl⟩, ?_⟩⟩
      · rcases result with ⟨rfl, _⟩ | ⟨up, rfl, _, _⟩ <;> trivial
      · rcases result with ⟨rfl, rfl⟩ | ⟨up, rfl, read, packet⟩
        · exact Or.inl ⟨rfl, rfl, Or.inl ⟨hinv, rfl, rfl⟩⟩
        · refine Or.inr (Or.inl ⟨up, .upward out, rfl, ?_, read, packet, hinv, rfl, rfl⟩)
          cases out with
          | none =>
            cases up with
            | Upward record => cases record <;> exact False.elim read
            | _ => exact False.elim read
          | transport => rfl
          | error => rfl
    · have haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := hne_not.mp hac_not
      have hac_acq : ac ≠ .Acquiring := by rw [hac_eq]; split_ifs <;> cases link <;> nofun
      have hmatch_f := match_cast_not ac hac_not
      by_cases hfrag : (h.more_fragments || (h.fragment_offset != 0#u16)) = true
      · have hnwh : ¬ Whole4 (wire p.val) := by
          intro ⟨hmf0, hfo0⟩
          have hmf_f : h.more_fragments = false := hmf.trans hmf0
          have hfo_0 : h.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (hfo.trans hfo0)
          simp [hmf_f, hfo_0] at hfrag
        obtain ⟨a, s', hfr_op, hlim', s1, q0, pre, hpre, hinv1, hs4x, he6x, hlim1, hbody⟩ :=
          v4_fragment_spec mem c e4 e6 g4 g6 s q hinv hunf hcnt_pos now t ht ht_lt link p h hot hwf hclean haddr hnwh
            hhl htl htos hid hfo hmf hpr hsrc hdst
        have harr_op : v4.arrive mem s now link p = ok (a, s') := by
          unfold v4.arrive; refine step_bind hot ?_; refine step_bind hac ?_; refine step_bind hmatch_f ?_
          simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, bind_ok, hfrag, hfr_op]
        rcases hbody with ⟨rfl, hs_eq, hst⟩ | ⟨rfl, hnow', q1, hst1, hrest⟩ | ⟨rfl, hnow', q1, hst1, hhd_d, hs4', he6'⟩
        · subst hs_eq
          exact ⟨.Done, s', harr_op, trivial, hlim',
            s', q0, pre, Or.inl hpre, hinv1, hs4x, he6x, Or.inr ⟨.recv4 (wire p.val) (castOf link) .none, q0, hst,
              rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv1, hs4x, he6x⟩⟩⟩⟩
        · refine ⟨.Done, s', harr_op, trivial, hlim',
            s1, q0, pre, Or.inl hpre, hinv1, hs4x, he6x, Or.inr ⟨.frag4 t (wire p.val) (castOf link), q1, hst1,
              rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩⟩
          rcases hrest with ⟨hi, a1, b1⟩ | ⟨ev2, q2, hst2, b1, b2, b3, b4, b5, hi2, a2, b2'⟩
          · exact Or.inl ⟨hi, a1.trans hs4x, b1.trans he6x⟩
          · exact Or.inr ⟨ev2, q2, hnow', hst2, b1, b2, b3, b4, b5, hi2, a2.trans hs4x, b2'.trans he6x⟩
        · exact ⟨.Held, s', harr_op, trivial, hlim',
            s1, q0, pre, Or.inl hpre, hinv1, hs4x, he6x, Or.inr ⟨.frag4 t (wire p.val) (castOf link), q1, hst1,
              rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩,
              Or.inr (Or.inr ⟨rfl, hnow', rfl, hhd_d, hs4'.trans hs4x, he6'.trans he6x⟩)⟩⟩
      · have hfrag_f : (h.more_fragments || (h.fragment_offset != 0#u16)) = false := Bool.eq_false_iff.mpr hfrag
        have hwh : Whole4 (wire p.val) := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hfrag_f
          exact ⟨by rw [← hmf, hfrag_f.1], by rw [← hfo, hfrag_f.2]; rfl⟩
        have hmc' : ac = .Multicast ↔
            Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧
              h.destination.val / 2 ^ 28 = 14 ∧ IsGroup4 g4 h.destination ∧
              ¬ IsLocal4 e4 h.destination ∧ ¬ IsBcast4 e4 h.destination := by
          refine ⟨fun h1 => ?_, fun ⟨h1, _, h2, h3, h4⟩ => hmc.mpr ⟨h1, h2, h3, h4⟩⟩
          obtain ⟨h1, h2, h3, h4⟩ := hmc.mp h1
          have hclsD : h.destination.val / 2 ^ 28 = 14 := by
            rcases h2 with h224 | hmem
            · rw [h224]; decide
            · exact (hinv.cfgOk.2.2.2.2.2.2.2.1 h.destination hmem).1
          exact ⟨h1, hclsD, h2, h3, h4⟩
        obtain ⟨a, h', hdel_op, ha_ok, hres⟩ :=
          v4_deliver_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos now t link p h ac hot hwf hclean hwh hmean_ex
            hhl htl httl hpr hsrc hdst hac_not hac_acq haddr hours hbc hmc'
        have harr_op : v4.arrive mem s now link p = ok (a, { s with host := h' }) := by
          unfold v4.arrive; refine step_bind hot ?_; refine step_bind hac ?_; refine step_bind hmatch_f ?_
          simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, bind_ok, hfrag_f, hdel_op]; rfl
        obtain ⟨ds, q0, hruns0, hq0, hnow0, ⟨h1, hinv1, hlim1, hnil1, hcons1⟩, hres⟩ := hres
        rcases hres with ⟨ev, q', hst, hbel, habv, hup, hdwn, htm, hinv', hlim', hs4', he6'⟩ |
            ⟨rfl, hlim0, hp1v, hrest, hinv0, hnil0⟩
        · refine ⟨a, { s with host := h' }, harr_op, by cases a <;> simp at ha_ok ⊢, hlim',
            { s with host := h1 }, q0, ds.map (Whole.Ev.outTooBig t),
            Or.inr ⟨ds, rfl, hruns0, hq0, hinv1, ⟨h1, rfl⟩, hlim1, fun hd => by rw [hnil1 hd],
              fun hd => (hcons1 hd).trans htc.symm⟩, hinv1, by rw [hq0], by rw [hq0],
            Or.inr ⟨ev, q', hst, hbel, habv, hdwn, ?_, ?_⟩⟩
          · rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · refine Or.inl ⟨htn, ?_⟩
              by_cases hd : ds = []
              · rw [hnw]; show s.host.now = h1.now; rw [hnil1 hd]
              · exact UScalar.eq_of_val_eq ((hnow0 hd).trans (hcons1 hd).symm)
            · exact Or.inr ⟨hts, hnw.trans htc.symm⟩
          · cases a with
            | Done => exact Or.inl ⟨rfl, hup, Or.inl ⟨hinv', hs4', he6'⟩⟩
            | Up u =>
              obtain ⟨u', hup_eq, hru, htr⟩ := hup
              exact Or.inr (Or.inl ⟨u, u', rfl, hup_eq, hru, htr, hinv', hs4', he6'⟩)
            | Held | Refused _ => exact False.elim ha_ok
        · exact ⟨.Done, { s with host := h' }, harr_op, trivial, hlim0, { s with host := h' }, q0,
            ds.map (Whole.Ev.outTooBig t),
            Or.inr ⟨ds, rfl, hruns0, hq0, hinv0, ⟨h', rfl⟩, hlim0, fun hd => by rw [hnil0 hd],
              fun hd => (hnow0 hd).trans htc.symm⟩, hinv0, by rw [hq0], by rw [hq0],
            Or.inl ⟨rfl, rfl, hp1v, hrest⟩⟩

end IpLayerV4

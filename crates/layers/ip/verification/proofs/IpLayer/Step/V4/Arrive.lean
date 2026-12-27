import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.V4.Arrive.V4Fragment
import IpLayer.Lemmas.V4.Arrive.V4FragmentMoves
import IpLayer.Lemmas.V4.Deliver.V4Deliver
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Lemmas.Arrive.IpMoves

/-! # IP layer proofs: V4 Arrive

This file: `step_bind`, `v4_arrive_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open IpLayerExpire (ArrivalPre)
open IpLayerId4 (IdsStep hostIds)
open IpLayerV6 (ReasmV6Inv)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- The state `s1`, `q0` the events `pre` (the expired reassemblies or settled owed frames) leave
before the IPv4 arrival of `p`, and what the arrival then does, ending in `a` and `s'`. -/
structure V4ArriveAfterPre
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  arrival_pre : ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
          IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  sent4 : q0.sent4 = q.sent4
  limit_last : s'.host.limit.last = s1.host.limit.last
  outcome : (a = .Done ∧ s' = s1 ∧
     (∀ link, Whole.controlOnly (hostOf c e4 e6 g4 g6) [] (.input (.ipv4 (wire p.val) link))) ∧
     IpLayerFrontFitting.LeftOwed mem s.host now) ∨
   ∃ ev q' i,
   Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 ev q' ∧ IdsStep c q0 (hostIds s1.host) ev q' i ∧
   (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv4 (wire p.val) (castOf link))] ∧
   (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
   (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
   (((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ s'.host.now = s1.host.now) ∨
    ((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ s'.host.now.val = t)) ∧
   ((a = .Done ∧ (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
     ((IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q0.errors6 ∧ i = hostIds s'.host) ∨
      (∃ drops left ev2 q2,
        s'.host.now.val = t ∧
        IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) t c.path_mtu_expiry_ms.2 q' drops left
          (IpLayerFrontFitting.RingRefuses (hostOf c e4 e6 g4 g6) { q' with owed := left } ev2) ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q' with owed := left } ev2 q2 ∧
        IdsStep c { q' with owed := left } i ev2 q2 (hostIds s'.host) ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev2 = [] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev2 = [] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev2 = [] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev2 = [] ∧
        ((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev2 = none ∨
         (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev2 = some t) ∧
        IpInv mem c e4 e6 g4 g6 s' q2 ∧ q2.sent4 = q.sent4 ∧ q2.errors6 = q0.errors6 ∧
        IpLayerFrontFitting.SilentForPath (hostOf c e4 e6 g4 g6) { q' with owed := left } ev2 ∧
        ∀ at_ k full group position field, ev2 ≠ .completeReasmFrag6 at_ k full group position field))) ∨
    (∃ u u', a = .Up u ∧ (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧
      ReadUp4 u u' ∧
      (∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4) ∧
      IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q0.errors6 ∧ i = hostIds s'.host) ∨
    (a = .Held ∧ s'.host.now.val = t ∧ (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
      Nonempty (V4HeldData mem c e4 e6 g4 g6 s' q') ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q0.errors6 ∧ i = hostIds s'.host))

/-- What `v4.arrive` does with the IPv4 packet `p`: its run to the arrival `a` and state `s'`,
never a refusal, and the events before it and what it refines. -/
structure V4ArrivePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : v4.arrive mem s now link p = ok (a, s')
  not_refused : match (generalizing := false) a with | .Refused _ => False | _ => True
  after_pre : ∃ s1 q0 pre, V4ArriveAfterPre mem c e4 e6 g4 g6 s q now t link p a s' s1 q0 pre

/-- **100% unconditional IPv4 arrival refinement (`v4.arrive`)**:
- Non-ICMP transport packets NEVER bail out on `icmp.len > 0`!
- Only an ICMPv4 Echo Request can bail out while the queue of owed messages is full (Form 2 `controlOnly`).
- Fragments refine `Whole.Step.recv4` (early drops) or `Whole.Step.frag4` (+ optional `dropReasm4`/`completeReasmIcmp4`/`Held` with `V4HeldData`).
- Preserves `s'.host.now.val = max now.val s.host.now.val` whenever a timed event is logged, and `s'.host.now = s.host.now` whenever only untimed events (or bail-out) occur! -/
theorem v4_arrive_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s', V4ArrivePost mem c e4 e6 g4 g6 s q now t link p a s' := by
  have htc : t = max (min now.val (U64.max - 1)) s.host.now.val := by omega
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  cases ot with
  | none =>
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv4 (wire p.val) (castOf link) .none) q := by
      by_cases allowed : SourceRouteAllowed4 ipChoices (wire p.val)
      · exact ⟨Or.inl ⟨allowed,
          ⟨fun hc => htaken ⟨hc.left.left, hc.left.right.right.right, allowed⟩,
           fun hc => htaken ⟨hc.left.left, hc.left.right.left, allowed⟩⟩,
          fun hc => htaken ⟨hc.right.left, hc.right.right.right.right, allowed⟩,
          fun hf => absurd ⟨hf.left, hf.right.left, allowed⟩ htaken⟩, rfl⟩
      · exact ⟨Or.inr ⟨allowed, rfl⟩, rfl⟩
    exact ⟨.Done, s, by unfold v4.arrive; rw [hot, bind_ok], trivial,
      s, q, [], Or.inl (.refl ..), hinv, rfl, rfl, Or.inr
        ⟨.recv4 (wire p.val) (castOf link) .none, q, _, hstep, .still rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
        Or.inl ⟨rfl, rfl, Or.inl ⟨hinv, rfl, rfl, rfl⟩⟩⟩⟩
  | some h =>
    obtain ⟨hwf, hclean, _, hmean_ex, hhl, htl, htos, hid, _, hmf, hfo, _, hpr, hsrc, hdst⟩ := htaken.left
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
        hinv.groups4Len hinv.groups4Take hinv.none_taken4 (by rw [hinv.cfgEq]) h.source h.destination link)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, hmc⟩ := haddr_iff
    by_cases hac_not : ac = .Not
    · have hna : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := fun ha => hne_not.mpr ha hac_not
      obtain ⟨a, out, hun⟩ := unaddressed4_arrive_spec mem s h q c e4 e6 g4 g6
        s4 hs4 hs4le hs4eq (by rw [hinv.cfgEq]) hinv.acquiring4 now link p hot (hac_not ▸ hac) hna
      have run := hun.run
      have hstep := hun.step
      have result := hun.outcome
      refine ⟨a, s, {
        run := run,
        not_refused := ?_,
        after_pre := ⟨s, q, [], {
          arrival_pre := Or.inl (.refl ..),
          inv := hinv,
          sent4 := rfl,
          limit_last := rfl,
          outcome := Or.inr ⟨.recv4 (wire p.val) (castOf link) out, q, _, hstep, .still rfl, rfl, rfl, rfl,
            Or.inl ⟨rfl, rfl⟩, ?_⟩ }⟩ }⟩
      · rcases result with ⟨rfl, _⟩ | ⟨up, rfl, _, _⟩ <;> trivial
      · rcases result with ⟨rfl, rfl⟩ | ⟨up, rfl, read, packet⟩
        · exact Or.inl ⟨rfl, rfl, Or.inl ⟨hinv, rfl, rfl, rfl⟩⟩
        · refine Or.inr (Or.inl ⟨up, .upward out, rfl, ?_, read, packet, hinv, rfl, rfl, rfl⟩)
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
        obtain ⟨a, s', hfrag_post⟩ :=
          v4_fragment_spec mem c e4 e6 g4 g6 s q hinv hinv6 hunf now t ht ht_lt link p h hot hwf hclean haddr hnwh
            hhl htl htos hid hfo hmf hpr hsrc hdst
        have hfr_op := hfrag_post.run
        obtain ⟨s1, q0, pre, hafter⟩ := hfrag_post.after_pre
        have hpre := hafter.arrival_pre
        have hinv1 := hafter.inv
        have hs4x := hafter.sent4
        have hlim' := hafter.limit_last
        have hbody := hafter.body
        have harr_op : v4.arrive mem s now link p = ok (a, s') := by
          unfold v4.arrive; refine step_bind hot ?_; refine step_bind hac ?_; refine step_bind hmatch_f ?_
          simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, bind_ok, hfrag, hfr_op]
        rcases hbody with ⟨rfl, hs_eq, hst⟩ | ⟨rfl, hnow', q1, i, htaken⟩ | ⟨rfl, hnow', q1, hheld⟩ | ⟨rfl, hnow', q', discarded⟩
        · subst hs_eq
          exact ⟨.Done, s', {
            run := harr_op,
            not_refused := trivial,
            after_pre := ⟨s', q0, pre, {
              arrival_pre := Or.inl hpre,
              inv := hinv1,
              sent4 := hs4x,
              limit_last := hlim',
              outcome := Or.inr ⟨.recv4 (wire p.val) (castOf link) .none, q0, _, hst, .still rfl,
                rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv1, hs4x, rfl, rfl⟩⟩⟩ }⟩ }⟩
        · refine ⟨.Done, s', {
            run := harr_op,
            not_refused := trivial,
            after_pre := ⟨s1, q0, pre, {
              arrival_pre := Or.inl hpre,
              inv := hinv1,
              sent4 := hs4x,
              limit_last := hlim',
              outcome := Or.inr ⟨_, q1, i, htaken.step, .silent rfl htaken.idle,
                rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩ }⟩ }⟩
          rcases htaken.after with ⟨hi, a1, b1, same⟩ | ⟨drops, left, ev2, q2, room, hq⟩
          · exact Or.inl ⟨hi, a1.trans hs4x, b1, same⟩
          · exact Or.inr ⟨drops, left, ev2, q2, hnow', room, hq.step, hq.ids, hq.below_nil, hq.above_nil, hq.up_nil,
              hq.down_nil, hq.time_ok, hq.inv, hq.sent4_eq.trans hs4x, hq.errors6_eq, hq.silent, hq.not_kept⟩
        · exact ⟨.Held, s', {
            run := harr_op,
            not_refused := trivial,
            after_pre := ⟨s1, q0, pre, {
              arrival_pre := Or.inl hpre,
              inv := hinv1,
              sent4 := hs4x,
              limit_last := hlim',
              outcome := Or.inr ⟨_, q1, _, hheld.step, .silent rfl hheld.idle,
                rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩,
                Or.inr (Or.inr ⟨rfl, hnow', rfl, hheld.data, hheld.sent4_eq.trans hs4x,
                  hheld.errors6_eq, rfl⟩)⟩ }⟩ }⟩
        · exact ⟨.Done, s', {
            run := harr_op,
            not_refused := trivial,
            after_pre := ⟨s1, q0, pre, {
              arrival_pre := Or.inl hpre,
              inv := hinv1,
              sent4 := hs4x,
              limit_last := hlim',
              outcome := Or.inr ⟨.discardOverlap4 t (wire p.val) (castOf link), q', _, discarded.step, .silent rfl discarded.idle,
                rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl,
                  Or.inl ⟨discarded.inv, discarded.sent4_eq.trans hs4x,
                    discarded.errors6_eq, rfl⟩⟩⟩ }⟩ }⟩
      · have hfrag_f : (h.more_fragments || (h.fragment_offset != 0#u16)) = false := Bool.eq_false_iff.mpr hfrag
        have hwh : Whole4 (wire p.val) := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hfrag_f
          exact ⟨by rw [← hmf, hfrag_f.1], by rw [← hfo, hfrag_f.2]; rfl⟩
        have hmc' : ac = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 link p h := by
          refine ⟨fun h1 => ?_, fun ⟨h1, _, h2, h3, h4⟩ => hmc.mpr ⟨h1, h2, h3, h4⟩⟩
          obtain ⟨h1, h2, h3, h4⟩ := hmc.mp h1
          have hclsD : h.destination.val / 2 ^ 28 = 14 := by
            rcases h2 with h224 | hmem
            · rw [h224]; decide
            · exact (hinv.cfgOk.groups4_ok h.destination hmem).1
          exact ⟨h1, hclsD, h2, h3, h4⟩
        obtain ⟨a, h', hdel⟩ :=
          v4_deliver_spec mem c e4 e6 g4 g6 s q hinv now t link p h ac hot hwf hclean hwh hmean_ex
            hhl htl hpr hsrc hdst hac_not hac_acq haddr hours hbc hmc'
        have hdel_op := hdel.run
        have ha_ok := hdel.not_refused
        have hres := hdel.settle
        have harr_op : v4.arrive mem s now link p = ok (a, { s with host := h' }) := by
          unfold v4.arrive; refine step_bind hot ?_; refine step_bind hac ?_; refine step_bind hmatch_f ?_
          simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, bind_ok, hfrag_f, hdel_op]; rfl
        obtain ⟨ds, q0, h1, hset⟩ := hres
        have hruns0 := hset.runs
        have hq0 := hset.q0_eq
        have hnow0 := hset.now_ticked
        obtain ⟨hinv1, hlim1, hids1, hnil1, hcons1⟩ := hset.host
        have hres := hset.outcome
        rcases hres with ⟨ev, q', hst, hids, hbel, habv, hup, hdwn, htm, hinv', hlim', hs4', he6'⟩ |
            ⟨rfl, hlim0, hids0, hctl, hrest, hinv0, hnil0⟩
        · refine ⟨a, { s with host := h' }, {
            run := harr_op,
            not_refused := by cases a <;> simp at ha_ok ⊢,
            after_pre := ⟨{ s with host := h1 }, q0, ds.map (Whole.Ev.outTooBig t), {
              arrival_pre := Or.inr ⟨ds, [],
                { pre_eq := (List.append_nil _).symm, ag_io := fun _ h => (by cases h), ag_silent := fun _ h => (by cases h),
                  runs := hruns0,
                  state_eq := IpLayerFrontFitting.owedAged_of_owed hq0, inv := hinv1,
                  host_only := ⟨h1, rfl⟩, limit_last := hlim1, ident4_eq := hids1,
                  none_dropped := fun hd => by rw [hnil1 (by simpa using hd)],
                  now_eq := fun hd => (hcons1 (by simpa using hd)).trans htc.symm }⟩,
              inv := hinv1,
              sent4 := by rw [hq0],
              limit_last := hlim'.trans hlim1.symm,
              outcome := Or.inr ⟨ev, q', _, hst, hids, hbel, habv, hdwn, ?_, ?_⟩ }⟩ }⟩
          · rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · refine Or.inl ⟨htn, ?_⟩
              by_cases hd : ds = []
              · rw [hnw]; show s.host.now = h1.now; rw [hnil1 hd]
              · exact UScalar.eq_of_val_eq ((hnow0 hd).trans (hcons1 hd).symm)
            · exact Or.inr ⟨hts, hnw.trans htc.symm⟩
          · cases a with
            | Done => exact Or.inl ⟨rfl, hup, Or.inl ⟨hinv', hs4', he6'.trans (by rw [hq0]), rfl⟩⟩
            | Up u =>
              obtain ⟨u', hup_eq, hru, htr⟩ := hup
              exact Or.inr (Or.inl ⟨u, u', rfl, hup_eq, hru, htr, hinv', hs4', he6'.trans (by rw [hq0]), rfl⟩)
            | Held | Refused _ => exact False.elim ha_ok
        · exact ⟨.Done, { s with host := h' }, {
            run := harr_op,
            not_refused := trivial,
            after_pre := ⟨{ s with host := h' }, q0, ds.map (Whole.Ev.outTooBig t), {
              arrival_pre := Or.inr ⟨ds, [],
                { pre_eq := (List.append_nil _).symm, ag_io := fun _ h => (by cases h), ag_silent := fun _ h => (by cases h),
                  runs := hruns0,
                  state_eq := IpLayerFrontFitting.owedAged_of_owed hq0, inv := hinv0,
                  host_only := ⟨h', rfl⟩, limit_last := hlim0, ident4_eq := hids0,
                  none_dropped := fun hd => by rw [hnil0 (by simpa using hd)],
                  now_eq := fun hd => (hnow0 (by simpa using hd)).trans htc.symm }⟩,
              inv := hinv0,
              sent4 := by rw [hq0],
              limit_last := rfl,
              outcome := Or.inl ⟨rfl, rfl, hctl, hrest⟩ }⟩ }⟩

end IpLayerV4

/-! ### What these calls may do to IP -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v4_arrive_moves (laws : MemLaws mem) {link : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {out} (ran : v4.arrive mem ip now link p = ok out) :
    IpMoves mem now ip out.2 (IpLayerTop.BringsRedirect4 (wire p.val) out.2.host ∧ out.1 = .Done) (¬ Whole4 (wire p.val)) := by
  walk ran out
  unfold v4.arrive
  answer_steps
  all_goals first
    | exact .refl _
    | exact .of_host (.same rfl rfl ⟨rfl, rfl⟩) rfl
    | exact fun _ ran =>
        have cut := IpLayerTop.not_whole_of_fragment ‹_› ‹_› ‹_›
        (v4_fragment_moves laws ran).imp (fun done => ⟨fun whole => absurd whole cut, done⟩) fun _ => cut
    | (rename_i ran
       refine .of_host ((v4_deliver_moves ran).imp fun ⟨icmp, from_, done⟩ => ⟨fun _ => ⟨?_, from_⟩, done⟩) rfl
       rw [← (IpLayerTop.taken_header ‹_›).protocol_eq, icmp]; unfold v4.ICMP; rfl)

end IpLayerMoves

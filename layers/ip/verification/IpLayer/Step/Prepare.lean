import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Prepare
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.Age
import IpLayer.Lemmas.DropTo
import IpLayer.Lemmas.SpecFields.HostStep

/-! # `Ip.prepare`: the owed queue settled, then reassembly expiry

This file: `PreparePost`, `PrepareOut`, `ip_prepare_out`, `ip_prepare_none`, `ip_prepare_spec_at`, `ip_prepare_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerExpire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- After preparation, a retained retry or a deferral at the effective clock
leaves the front message unoffered. -/
def DeferredNow (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) : Prop :=
  s'.retry ≠ none ∨ s'.deferred_at.val = max (callNow now).val s'.host.now.val

def RetryPending
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (retry : fictionet_core.layer.Retry) : Prop :=
  match retry with
  | .At target => max (callNow now).val s.host.now.val < target.val
  | .OnLowerProgress => True

/-- The facts `ip_prepare_out` gives about `Ip.prepare` from `s` and `q` at `now`, answering `o` and leaving
`s'` and `q'`, with the events `ag`, `ds` and `es`. -/
structure PreparePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State)
    (ag : List Whole.Ev) (ds : List StackBoundary.Frame) (es : List Whole.Ev) : Prop where
  prepare_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s')
  inv : IpInv mem c e4 e6 g4 g6 s' q'
  owed_before : Owes mem s.host.icmp q.owed
  v6_inv : ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm
  want_ne_zero : s'.host.want_wake ≠ 0#u64
  /-- A wake-up asked for and not yet due stays asked for. -/
  want_arm : (s.host.want_wake = 0#u64 ∨
        (s.host.want_wake ≠ core.num.U64.MAX ∧ max (min now.val (U64.max - 1)) s.host.now.val < s.host.want_wake.val)) →
        s'.host.want_wake ≠ core.num.U64.MAX
  /-- The wake-up's weight (`wantWeight`) does not grow. -/
  want_weight : wantWeight s'.host.want_wake ≤ wantWeight s.host.want_wake
  /-- The wake-up asked for is after the call's time. -/
  want_gt : max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1 → max (min now.val (U64.max - 1)) s.host.now.val < s'.host.want_wake.val
  /-- At the clock's end, the wake-up asked for is the clock's end or never. -/
  want_late : U64.max - 1 ≤ max (min now.val (U64.max - 1)) s.host.now.val → U64.max - 1 ≤ s'.host.want_wake.val
  /-- A wake-up that came due is cleared. -/
  want_clear : s.host.want_wake ≠ 0#u64 → s.host.want_wake ≠ core.num.U64.MAX →
        s.host.want_wake.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
        s'.host.want_wake = core.num.U64.MAX
  ident4_wake_eq : s'.host.ident4_wake =
    if identificationDue s.host (callNow now) then 0#u64 else s.host.ident4_wake
  count_eq : s'.host.icmp.count = s.host.icmp.count
  /-- Preparation can clear a retained retry only when offering a header. -/
  deferral : (s'.deferred_at = s.deferred_at ∧ s'.retry = s.retry) ∨
    (s'.deferred_at = core.num.U64.MAX ∧ s'.retry = none ∧ s.retry ≠ none ∧ o ≠ none)
  /-- A retry left on a readable front still addresses that hop and is pending. -/
  retry_wait : ∀ unit hop retry,
    icmp.Icmp.front mem s'.host.icmp = ok (some unit) → s'.retry = some (hop, retry) →
      addrOf hop = addrOf unit.requested.next_hop ∧ RetryPending s' now retry
  /-- Deferred at the call's clock: no answer. -/
  deferred_none : DeferredNow s' now → o = none
  /-- With no events the clock stays. -/
  now_idle : ag = [] → ds = [] → es = [] → s'.host.now = s.host.now
  /-- With events the clock moves to the call's time. -/
  now_moved : ag ≠ [] ∨ ds ≠ [] ∨ es ≠ [] → s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  /-- Each expiry event frees one reassembly slot. -/
  active_eq : activeSlots mem s' + es.length = activeSlots mem s
  /-- Each drop takes one frame off the owed queue; each expiry may add one. -/
  owed_len_le : s'.host.icmp.len.val + ds.length ≤ s.host.icmp.len.val + es.length
  /-- Clock work alone does not change the owed frames. -/
  owed_kept : ds = [] → es = [] → q'.owed = q.owed
  reasm_sub : ∀ kr ∈ q'.reasm, kr ∈ q.reasm
  earliest_gt : max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1 →
        max (min now.val (U64.max - 1)) s.host.now.val < s'.reasm.earliest.val
  /-- At the clock's end, the next reassembly wake is the clock's end or never. -/
  earliest_late : U64.max - 1 ≤ max (min now.val (U64.max - 1)) s.host.now.val →
        U64.max - 1 ≤ s'.reasm.earliest.val
  /-- With a deadline due and the clock in range, a slot is freed. -/
  progress : s.reasm.earliest.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
        max (min now.val (U64.max - 1)) s.host.now.val < U64.max →
        (s.reasm.earliest.val < U64.max - 1 ∨ ∀ kr ∈ q.reasm, kr.2.deadline < U64.max) →
        activeSlots mem s' < activeSlots mem s
  /-- The ageing of the learned estimates, the drops and then the expiries run from `q` to `q'`. -/
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (ag ++ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es) q'
  /-- The events take and give nothing and are at the call's time. -/
  silent : ∀ e ∈ ag ++ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es,
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some (max (min now.val (U64.max - 1)) s.host.now.val)
  /-- No answer and no deferral at the call's clock: the owed queue, settled at the call's time, holds no message. -/
  none_left : o = none → ¬ DeferredNow s' now → ¬ IpLayerFrontFitting.LeftOwed mem s.host (callNow now)
  /-- Deferred at the call's clock: no answer, and the messages the owed queue, settled at the call's time, holds stay owed. -/
  none_left_deferred : DeferredNow s' now → IpLayerFrontFitting.LeftOwed mem s.host (callNow now) →
    o = none ∧ q'.owed ≠ [] ∧ s'.host.icmp.len ≠ 0#usize
  owed_nil_none : q'.owed = [] → o = none
  none_owed_nil : o = none → ¬ DeferredNow s' now → q'.owed = []
  /-- The answer is the header of the first owed frame, which fits its path. -/
  front : ∀ f rest, q'.owed = f :: rest → ¬ DeferredNow s' now →
        ∃ hd, o = some hd ∧ hd.len.val = f.bytes.length ∧ hd.len.val ≤ c.mtu.val ∧
          addrOf hd.requested.next_hop = f.nextHop ∧
          hd.requested.bytes.val = f.bytes.length ∧
          hd.requested.tos.val = f.tos ∧ hd.least.val = 0 ∧
          (decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
            f.bytes.length ≤ min (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
              (q'.paths.sendLimit (q'.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)))
  /-- No reassembly left is due at the call's time. -/
  not_due : ∀ kr ∈ q'.reasm, max (min now.val (U64.max - 1)) s.host.now.val < kr.2.deadline

/-- What `Ip.prepare` answers and leaves, with the facts `PreparePost` states about them. -/
structure PrepareOut
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) : Type where
  o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
  s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
  q' : Whole.State
  ag : List Whole.Ev
  ds : List StackBoundary.Frame
  es : List Whole.Ev
  post : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es

/-- `Ip.prepare` from `s` and the records `q` at `now`, leaving `s'` and the
records `q'`. With a learned path MTU it first moves the clock to the call's
time and ages the learned estimates to it (`ag`, one silent `age`); its other
events are the drops `ds` (`outTooBig`, the longest outgrown prefix of the owed
queue) and then the reassembly expiry events `es`, all at
`max (callNow now) s.host.now` and taking and giving nothing. It keeps the invariants,
moves the clock to that time exactly when it made events, and makes
`activeSlots` progress when a deadline is due and the queue had room. The
answer `o` is the header of the message at the head of `q'.owed`, which fits
its path when no retry or deferral blocks it. With no answer and no deferral,
the owed queue settles to nothing. No reassembly deadline remains due. -/
theorem ip_prepare_out
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) :
    Nonempty (PrepareOut mem c e4 e6 g4 g6 s q now) := by
  have hnow_lt := hinv.nowBelowMax
  have hn_le : (callNow now).val ≤ U64.max - 1 := by rw [callNow_val]; omega
  have hmin : min (callNow now).val (U64.max - 1) = (callNow now).val := Nat.min_eq_left hn_le
  obtain ⟨ww1, hwakePost⟩ :=
    prepare_want_wake_spec s.host.want_wake (callNow now) s.host.now
  have hww_step := hwakePost.run; have hww1_ne0 := hwakePost.ne_zero
  have hww1_arm := hwakePost.ne_max; have hww1_wt := hwakePost.weight_le
  have hww1_gt := hwakePost.after_now; have hww1_clr := hwakePost.passed
  let h0 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with want_wake := ww1 }
  have hinv0 : IpInv mem c e4 e6 g4 g6 { s with host := h0 } q :=
    IpInvFrame.inv_frame hinv [.wantWake] []
        (by ip_frame_same)
        (by ip_frame_same)
        (by ip_frame_rest)
  have hr46z : (s.host.routes4_len ||| s.host.routes6_len) = 0#usize := by
    rw [hinv.routes4Empty, hinv.routes6Empty]; decide
  have idClock := prepare_identification_clock mem h0 (callNow now) (by omega)
  obtain ⟨h0p, idRun, idDue, idIdle⟩ := idClock
  have idTest : identificationDue h0 (callNow now) ↔ identificationDue s.host (callNow now) := Iff.rfl
  let idWake := if identificationDue s.host (callNow now) then 0#u64 else s.host.ident4_wake
  have idPost : h0p = { h0 with now := h0p.now, ident4_wake := idWake } := by
    by_cases due : identificationDue h0 (callNow now)
    · obtain ⟨_, _, hs⟩ := idDue due
      rw [hs, show idWake = 0#u64 by exact ite_eq_left (idTest.mp due)]
    · rw [idIdle due, show idWake = s.host.ident4_wake by exact ite_eq_right (fun d => due (idTest.mpr d))]
  have idClockMax : max (callNow now).val h0p.now.val = max (callNow now).val s.host.now.val := by
    by_cases due : identificationDue h0 (callNow now)
    · obtain ⟨_, t, hs⟩ := idDue due
      rw [hs]
      change _ = max (callNow now).val s.host.now.val at t
      rw [t, Nat.max_eq_right (Nat.le_max_left _ _)]
    · rw [idIdle due]
  have idClockLe : s.host.now.val ≤ h0p.now.val := by
    by_cases due : identificationDue h0 (callNow now)
    · obtain ⟨_, ht, hs⟩ := idDue due
      rw [hs]
      rw [ht]; exact Nat.le_max_right _ _
    · rw [idIdle due]
  have callClockLt : max (callNow now).val s.host.now.val < U64.max :=
    max_lt (Nat.lt_of_le_of_lt hn_le (Nat.sub_lt (Nat.zero_lt_of_lt hnow_lt) (by decide))) hnow_lt
  have idClockLt : h0p.now.val < U64.max := by
    have hbound := callClockLt
    rw [← idClockMax] at hbound
    exact lt_of_le_of_lt (Nat.le_max_right _ _) hbound
  have hinv0p : IpInv mem c e4 e6 g4 g6 { s with host := h0p } q := by
    have hc := IpLayerV4.ipInv_with_now hinv0 h0p.now idClockLe idClockLt
    rw [idPost]
    refine IpInvFrame.inv_frame hc [.ident4Wake] [] (by ip_frame_same) (by ip_frame_same) ?_
    ip_frame_rest
    case ident4Deadline =>
      change idWake.val ≤ h0p.now.val + U64.max / 2
      dsimp only [idWake]
      split_ifs
      · exact Nat.zero_le _
      · exact hc.ident4Deadline
  -- The path MTU clock, and the learned estimates aged to it.
  obtain ⟨h0c, qa, ag, hclk, hc_eq, hinvc, hruns_ag, hag_io, hag_nil, hag_cons, hqa_shape, hqa_aged,
      hc_max⟩ : ∃ (h0c : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qa : Whole.State) (ag : List Whole.Ev),
      Host.path_mtu_clock mem h0p (callNow now) = ok h0c ∧
      h0c = { s.host with want_wake := ww1, now := h0c.now, ident4_wake := idWake } ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h0c } qa ∧
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) ag qa ∧
      (∀ e ∈ ag,
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some (max (callNow now).val s.host.now.val)) ∧
      (ag = [] → h0c = h0 ∧ qa = q) ∧
      (ag ≠ [] → h0c.now.val = (max (callNow now).val s.host.now.val)) ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := qa.aged } ∧
      (h0c.has_pmtu6 = true → qa.aged = max (callNow now).val h0c.now.val) ∧
      max (callNow now).val h0c.now.val = (max (callNow now).val s.host.now.val) := by
    by_cases learned : (h0p.has_pmtu4 || h0p.has_pmtu6) = true
    · obtain ⟨eff, hc, htickPost⟩ := host_tick_val mem h0p (callNow now)
      have htick := htickPost.run; have heff := htickPost.eff_val; have hhc := htickPost.host_eq
      subst hhc
      have heffT : eff.val = (max (callNow now).val s.host.now.val) := by
        rw [heff, hmin, Nat.max_comm, idClockMax]
      have hge : s.host.now.val ≤ eff.val := by omega
      have hgeP : h0p.now.val ≤ eff.val := by rw [← idClockMax] at heffT; omega
      have hinv_c : IpInv mem c e4 e6 g4 g6 { s with host := { h0p with now := eff } } q :=
        IpLayerV4.ipInv_with_now hinv0p eff hgeP (heffT ▸ callClockLt)
      obtain ⟨ev, qa, hage⟩ := IpLayerAge.ip_age hinv_c eff.val
        (Nat.le_trans hinv.agedLe hge) (le_refl _)
      refine ⟨{ h0p with now := eff }, qa, [ev], ?_, ?_, hage.inv, ?_, ?_, fun h => absurd h (List.cons_ne_nil _ _),
        fun _ => heffT, (by rw [hage.aged_eq]; exact hage.state_eq), fun _ => ?_, ?_⟩
      · rw [IpLayerPmtu.path_mtu_clock_eq, ite_eq_left learned, htick, bind_ok]; rfl
      · rw [idPost]
      · exact IpLayerFrontFitting.runs_cons hage.step (.nil rfl)
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨hage.below_nil, hage.above_nil, hage.up_nil, hage.down_nil, by rw [hage.time_eq, heffT]⟩
      · rw [hage.aged_eq]
        show eff.val = max (callNow now).val eff.val
        omega
      · show max (callNow now).val eff.val = (max (callNow now).val s.host.now.val)
        omega
    · have hidle : Host.path_mtu_clock mem h0p (callNow now) = ok h0p := by
        rw [IpLayerPmtu.path_mtu_clock_eq, ite_eq_right learned]
      by_cases due : identificationDue h0 (callNow now)
      · obtain ⟨eff, ht, he⟩ := idDue due
        have timed : h0p.now.val = max (callNow now).val s.host.now.val := by rw [he]; exact ht
        obtain ⟨ev, qa, age⟩ := IpLayerAge.ip_age hinv0p h0p.now.val
          (Nat.le_trans hinv.agedLe idClockLe) (le_refl _)
        refine ⟨h0p, qa, [ev], hidle, idPost, age.inv, IpLayerFrontFitting.runs_cons age.step (.nil rfl),
          ?_, fun h => absurd h (List.cons_ne_nil _ _), fun _ => timed,
          (by rw [age.aged_eq]; exact age.state_eq), fun h6 => ?_, idClockMax⟩
        · intro e he
          have eq : e = ev := List.mem_singleton.mp he
          subst eq
          exact ⟨age.below_nil, age.above_nil, age.up_nil, age.down_nil, age.time_eq.trans (congrArg some timed)⟩
        · exact absurd (by simp [h6]) learned
      · have same := idIdle due
        refine ⟨h0p, q, [], hidle, idPost, hinv0p, .nil rfl, fun _ h => (by cases h), fun _ => ⟨same, rfl⟩,
          fun h => absurd rfl h, rfl, fun h6 => ?_, idClockMax⟩
        exact absurd (by simp [h6]) learned
  have hc_icmp : h0c.icmp = s.host.icmp := by rw [hc_eq]
  have hc_ww : h0c.want_wake = ww1 := by rw [hc_eq]
  have hc_id : h0c.ident4_wake = idWake := by rw [hc_eq]
  have hc_reasm : qa.reasm = q.reasm := by rw [hqa_shape]
  have hprep_body :
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      (do
        let h1 ← if h0c.icmp.len != 0#usize then Host.settle_owed mem h0c (callNow now) else ok h0c
        let self1 ←
          if s.reasm.earliest != core.num.U64.MAX then do
            let eff ← if (callNow now) > h1.now then ok (callNow now) else ok h1.now
            let i2 ← reasm.Reassembly.wake mem s.reasm
            if i2 <= eff then Ip.expire mem { s with host := h1 } eff
            else ok { s with host := h1 }
          else ok { s with host := h1 }
        let o ← icmp.Icmp.front mem self1.host.icmp
        match o with
        | none => ok (none, self1)
        | some unit =>
          let eff ← lift (core.cmp.impls.OrdU64.max (callNow now) self1.host.now)
          match self1.retry with
          | none =>
            if self1.deferred_at = eff
            then ok (none, self1)
            else ok (o, self1)
          | some p5 =>
            let (hop, retry) := p5
            let b3 ← icmp.same_hop hop unit.requested.next_hop
            if b3
            then
              match retry with
              | fictionet_core.layer.Retry.At «at» =>
                if eff >= «at»
                then
                  let self2 ←
                    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
                      mem self1
                  ok (o, self2)
                else ok (none, self1)
              | fictionet_core.layer.Retry.OnLowerProgress => ok (none, self1)
            else
              let self2 ←
                Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
                  mem self1
              ok (o, self2)) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [call_time_eq, bind_ok, hww_step, bind_ok]
    simp only [lift, hr46z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    rw [show { s.host with want_wake := ww1 } = h0 from rfl]
    by_cases none : h0.ident4_wake = 0#u64
    · have idle : h0p = h0 := idIdle (fun due => due.1 (congrArg UScalar.val none))
      rw [idle] at hclk
      rw [ite_eq_right (show ¬ (h0.ident4_wake != 0#u64) = true by simp [none]), bind_ok]
      change (Host.path_mtu_clock mem h0 (callNow now) >>= _) = _
      rw [hclk, bind_tc_ok]
      rfl
    · have armed : (h0.ident4_wake != 0#u64) = true := by simp [none]
      rw [ite_eq_left armed]
      obtain ⟨eff, ticked, tick⟩ := host_tick_val mem h0 (callNow now)
      have tickState (due : identificationDue h0 (callNow now)) :
          h0p = { ticked with ident4_wake := 0#u64 } := by
        obtain ⟨t, ht, eq⟩ := idDue due
        have te : t = eff := UScalar.eq_of_val_eq (by rw [ht, tick.eff_val, hmin, Nat.max_comm])
        rw [eq, te, tick.host_eq]
      have nz : h0.ident4_wake.val ≠ 0 := fun h => none (UScalar.eq_of_val_eq h)
      by_cases call : h0.ident4_wake ≤ callNow now
      · have hs := tickState ⟨nz, Nat.le_trans call (Nat.le_max_left _ _)⟩
        change s.host.ident4_wake ≤ callNow now at call
        rw [ite_eq_left call, tick.run, bind_ok]
        change Aeneas.Std.bind (ok _) _ = _
        rw [bind_ok]
        change (Host.path_mtu_clock mem { ticked with ident4_wake := 0#u64 } (callNow now) >>= _) = _
        rw [← hs, hclk, bind_tc_ok]
        rfl
      · by_cases current : h0.ident4_wake ≤ h0.now
        · have hs := tickState ⟨nz, Nat.le_trans current (Nat.le_max_right _ _)⟩
          change ¬ s.host.ident4_wake ≤ callNow now at call
          change s.host.ident4_wake ≤ s.host.now at current
          rw [ite_eq_right call, ite_eq_left current, tick.run, bind_ok]
          change Aeneas.Std.bind (ok _) _ = _
          rw [bind_ok]
          change (Host.path_mtu_clock mem { ticked with ident4_wake := 0#u64 } (callNow now) >>= _) = _
          rw [← hs, hclk, bind_tc_ok]
          rfl
        · have idle : h0p = h0 := idIdle (by
            intro due
            have hc : ¬ h0.ident4_wake.val ≤ (callNow now).val := call
            have hh : ¬ h0.ident4_wake.val ≤ h0.now.val := current
            have := due.2
            omega)
          rw [idle] at hclk
          change ¬ s.host.ident4_wake ≤ callNow now at call
          change ¬ s.host.ident4_wake ≤ s.host.now at current
          rw [ite_eq_right call, ite_eq_right current, bind_ok]
          change (Host.path_mtu_clock mem h0 (callNow now) >>= _) = _
          rw [hclk, bind_tc_ok]
          rfl
  -- The settle part.
  obtain ⟨h1, q1, ds, hsettlePost⟩ := prepare_settle_part mem c e4 e6 g4 g6 s qa (callNow now) h0c hinvc hqa_aged
  have hset := hsettlePost.run; have hinv1 := hsettlePost.inv; have hruns1 := hsettlePost.runs
  have hq1eq := hsettlePost.state_eq; have hq1rest := hsettlePost.rest
  have hww_h1 := hsettlePost.want_wake_eq; have hcnt_h1 := hsettlePost.icmp_count_eq
  have hlen_h1 := hsettlePost.icmp_len; have hnow_nil1 := hsettlePost.now_kept
  have hnow_cons1 := hsettlePost.now_eq; have hfits1 := hsettlePost.fits
  rw [hmin, hc_max] at hruns1 hnow_cons1
  have hq1reasm : q1.reasm = q.reasm := by rw [hq1eq]; exact hc_reasm
  have hinv6_1 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm := by rw [hq1reasm]; exact hinv6
  have ht1 : max (callNow now).val h1.now.val = (max (callNow now).val s.host.now.val) := by
    by_cases hd : ds = []
    · rw [hnow_nil1 hd]; exact hc_max
    · rw [hnow_cons1 hd]; exact Nat.max_eq_right (Nat.le_max_left _ _)
  -- The expiry part.
  obtain ⟨s2, q2, es, hexpPost⟩ :=
    prepare_expire_part mem c e4 e6 g4 g6 { s with host := h1 } q1 (callNow now) hinv1 hinv6_1
      (by rw [hq1reasm]; exact hunfq) (by rw [ht1]; exact callClockLt)
  have hexp := hexpPost.run; have hinv2 := hexpPost.inv; have hinv6_2 := hexpPost.inv6
  have hww2 := hexpPost.want_wake_eq; have hcnt2 := hexpPost.icmp_count_eq
  have hnow_nil2 := hexpPost.now_kept; have hnow_cons2 := hexpPost.now_eq
  have hact2 := hexpPost.active_slots; have hlen2 := hexpPost.icmp_len_le
  have hsub2 := hexpPost.reasm_sub; have hearl2 := hexpPost.earliest_after
  have hprog2 := hexpPost.progress; have hruns2 := hexpPost.runs; have hio2 := hexpPost.io
  have hndue2 := hexpPost.not_due; have hgrow2 := hexpPost.grows
  have hexp' :
      (if s.reasm.earliest != core.num.U64.MAX then do
          let eff ← if (callNow now) > h1.now then ok (callNow now) else ok h1.now
          let i2 ← reasm.Reassembly.wake mem s.reasm
          if i2 <= eff then Ip.expire mem { s with host := h1 } eff
          else ok { s with host := h1 }
        else ok { s with host := h1 }) = ok s2 := hexp
  -- The answer.
  obtain ⟨o0, hfront, hnil_o, hcons_o⟩ := front_spec mem s2.host.icmp q2.owed hinv2.owed
  let eff2 := core.cmp.impls.OrdU64.max (callNow now) s2.host.now
  let cleared := { s2 with deferred_at := core.num.U64.MAX, retry := none }
  have hcleared : ¬ DeferredNow cleared now := by
    have clock : s2.host.now.val < U64.max := hinv2.nowBelowMax
    unfold DeferredNow
    change ¬ (none ≠ none ∨ _)
    simp only [ne_eq, not_true_eq_false, false_or]
    change ¬ core.num.U64.MAX.val = max (callNow now).val s2.host.now.val
    rw [show core.num.U64.MAX.val = U64.max by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]]
    exact ne_of_gt (max_lt (by omega) clock)
  have hprep_eq := hprep_body
  rw [hset, bind_ok, hexp', bind_ok, hfront, bind_ok] at hprep_eq
  let Waits
      (front : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
      (next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
    ∀ unit hop retry, front = some unit → next.retry = some (hop, retry) →
      addrOf hop = addrOf unit.requested.next_hop ∧ RetryPending next now retry
  let Answer
      (front o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
      (s3 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      ok (o, s3) ∧
    (s3 = s2 ∨ (s3 = cleared ∧ s2.retry ≠ none ∧ o ≠ none)) ∧
    (¬ DeferredNow s3 now → o = front) ∧
    (DeferredNow s3 now → o = none) ∧
    (front = none → o = none) ∧ Waits front s3
  have hanswer : ∃ o s3, Answer o0 o s3 := by
    cases hfrontChoice : o0 with
    | none =>
      exact ⟨none, s2, by simpa only [hfrontChoice] using hprep_eq, Or.inl rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ _ _ present => by cases present⟩
    | some hd =>
      rw [hfrontChoice] at hprep_eq
      cases hretry : s2.retry with
      | none =>
        have defer : DeferredNow s2 now ↔ s2.deferred_at = eff2 := by
          simp only [DeferredNow, hretry, ne_eq, not_true_eq_false, false_or, eff2]
          rw [← core.cmp.impls.OrdU64.max_val]
          exact ⟨UScalar.eq_of_val_eq, fun h => congrArg UScalar.val h⟩
        by_cases blocked : s2.deferred_at = eff2
        · exact ⟨none, s2, by simpa only [lift, bind_ok, hretry, eff2, blocked, ↓reduceIte]
            using hprep_eq, Or.inl rfl, fun h => (h (defer.mpr blocked)).elim, fun _ => rfl,
            fun _ => rfl, fun _ _ _ _ retained => by rw [hretry] at retained; cases retained⟩
        · exact ⟨some hd, s2, by simpa only [lift, bind_ok, hretry, eff2, blocked, ↓reduceIte]
            using hprep_eq, Or.inl rfl, fun _ => rfl, fun h => (blocked (defer.mp h)).elim,
            (fun h => by cases h), fun _ _ _ _ retained => by rw [hretry] at retained; cases retained⟩
      | some held =>
        obtain ⟨hop, retry⟩ := held
        have blocked : DeferredNow s2 now := Or.inl (by simp [hretry])
        have offered (h :
            Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
              ok (some hd, cleared)) :
            ∃ o s3, Answer (some hd) o s3 :=
          ⟨some hd, cleared, h, Or.inr ⟨rfl, by simp [hretry], by simp⟩, fun _ => rfl, fun h => (hcleared h).elim,
            (fun h => by cases h), fun _ _ _ _ retained => by cases retained⟩
        have waiting (h :
            Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
              ok (none, s2))
            (same : addrOf hop = addrOf hd.requested.next_hop)
            (pending : RetryPending s2 now retry) :
            ∃ o s3, Answer (some hd) o s3 := by
          refine ⟨none, s2, h, Or.inl rfl, fun h => (h blocked).elim, fun _ => rfl, fun _ => rfl, ?_⟩
          intro unit heldHop heldRetry unitEq retained
          rw [hretry, Option.some.injEq, Prod.mk.injEq] at retained
          obtain ⟨rfl, rfl⟩ := retained
          obtain rfl := Option.some.inj unitEq
          exact ⟨same, pending⟩
        simp only [lift, bind_ok, hretry, IpLayerDropTo.same_hop_spec, decide_eq_true_eq,
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked]
          at hprep_eq
        cases retry with
        | At target =>
          change _ = (if addrOf hop = addrOf hd.requested.next_hop then
            (if eff2 ≥ target then ok (some hd, cleared) else ok (none, s2))
            else ok (some hd, cleared)) at hprep_eq
          by_cases matching : addrOf hop = addrOf hd.requested.next_hop
          · rw [ite_eq_left matching] at hprep_eq
            by_cases reached : eff2 ≥ target
            · exact offered (by simpa only [reached, ↓reduceIte] using hprep_eq)
            · refine waiting (by simpa only [reached, ↓reduceIte] using hprep_eq) matching ?_
              have future : eff2.val < target.val := Nat.lt_of_not_ge reached
              simpa only [RetryPending, eff2, core.cmp.impls.OrdU64.max_val] using future
          · exact offered (by rwa [ite_eq_right matching] at hprep_eq)
        | OnLowerProgress =>
          change _ = (if addrOf hop = addrOf hd.requested.next_hop then
            ok (none, s2) else ok (some hd, cleared)) at hprep_eq
          by_cases matching : addrOf hop = addrOf hd.requested.next_hop
          · exact waiting (by rwa [ite_eq_left matching] at hprep_eq) matching trivial
          · exact offered (by rwa [ite_eq_right matching] at hprep_eq)
  obtain ⟨o, s3, hprep, hstate, ho_live, ho_dead, ho_empty, hwait⟩ := hanswer
  have hhost : s3.host = s2.host := by rcases hstate with rfl | ⟨rfl, _⟩ <;> rfl
  have hreasm : s3.reasm = s2.reasm := by rcases hstate with rfl | ⟨rfl, _⟩ <;> rfl
  have hactive : activeSlots mem s3 = activeSlots mem s2 := by
    rcases hstate with rfl | ⟨rfl, _⟩ <;> rfl
  have hinv3 : IpInv mem c e4 e6 g4 g6 s3 q2 := by
    rcases hstate with rfl | ⟨rfl, _⟩
    · exact hinv2
    · exact IpInvFrame.inv_frame hinv2 [.deferredAt] [] (by ip_frame_same) (by ip_frame_same) (by ip_frame_rest)
  have hdeferral : (s3.deferred_at = s.deferred_at ∧ s3.retry = s.retry) ∨
      (s3.deferred_at = core.num.U64.MAX ∧ s3.retry = none ∧ s.retry ≠ none ∧ o ≠ none) := by
    rcases hstate with rfl | ⟨rfl, hadRetry, offered⟩
    · exact Or.inl ⟨hexpPost.deferred_eq, hexpPost.retry_eq⟩
    · exact Or.inr ⟨rfl, rfl, by simpa only [hexpPost.retry_eq] using hadRetry, offered⟩
  have hwaiting : ∀ unit hop retry,
      icmp.Icmp.front mem s3.host.icmp = ok (some unit) → s3.retry = some (hop, retry) →
        addrOf hop = addrOf unit.requested.next_hop ∧ RetryPending s3 now retry := by
    intro unit hop retry readable held
    rw [hhost, hfront, Result.ok.injEq] at readable
    exact hwait unit hop retry readable held
  obtain ⟨⟨x, hx, hxs⟩, hpaths2⟩ := hgrow2
  have hnone_nil : o = none → ¬ DeferredNow s3 now → q2.owed = [] := by
    intro ho hd
    rw [ho_live hd] at ho
    cases hq2 : q2.owed with
    | nil => rfl
    | cons f rest =>
      obtain ⟨hd, hsome, _⟩ := hcons_o f rest hq2
      rw [ho] at hsome; cases hsome
  have hleft_deferred : DeferredNow s3 now → IpLayerFrontFitting.LeftOwed mem s.host (callNow now) →
      o = none ∧ q2.owed ≠ [] ∧ s3.host.icmp.len ≠ 0#usize := by
    intro hdn hleft
    have hleft_c : IpLayerFrontFitting.LeftOwed mem h0c (callNow now) := by
      rw [hc_eq]
      exact IpLayerFrontFitting.leftOwed_clock mem s.host ww1 h0c.now (callNow now) hc_max hleft
    have hpos := hsettlePost.left hleft_c
    have hlen1 := hinv1.owed.frames_len
    have hlen2 := hinv2.owed.frames_len
    have hq2ne : q2.owed ≠ [] := by
      intro hq2
      rw [hx] at hq2
      have hq1nil : q1.owed = [] := (List.append_eq_nil_iff.mp hq2).1
      rw [hq1nil] at hlen1
      change 0 = h1.icmp.len.val at hlen1
      omega
    refine ⟨ho_dead hdn, hq2ne, fun hz => hq2ne ?_⟩
    rw [hhost] at hz
    rw [hz] at hlen2
    exact List.eq_nil_of_length_eq_zero (by simpa using hlen2)
  have hcnt_s2 : s2.host.icmp.count = s.host.icmp.count := by
    rw [hcnt2, hcnt_h1, hc_icmp]
  refine ⟨{
    o := o, s' := s3, q' := q2, ag := ag, ds := ds, es := es,
    post := {
      prepare_eq := hprep, inv := hinv3, owed_before := hinv.owed, v6_inv := hinv6_2, want_ne_zero := ?_, want_arm := ?_,
      want_weight := ?_, want_gt := ?_, want_late := ?_, want_clear := ?_,
      ident4_wake_eq := by rw [hhost]; exact hexpPost.ident4_wake_eq.trans (hsettlePost.ident4_wake_eq.trans hc_id),
      count_eq := by rw [hhost]; exact hcnt_s2,
      deferral := hdeferral, retry_wait := hwaiting, deferred_none := ho_dead, now_idle := ?_,
      now_moved := ?_, active_eq := ?_, owed_len_le := ?_, owed_kept := ?_, reasm_sub := ?_, earliest_gt := ?_, earliest_late := ?_,
      progress := ?_, runs := ?_, silent := ?_, none_left := ?_,
      none_left_deferred := hleft_deferred,
      owed_nil_none := ?_, none_owed_nil := hnone_nil, front := ?_, not_due := ?_ } }⟩
  all_goals try rw [← callNow_val]
  all_goals try rw [hhost]
  all_goals try rw [hreasm]
  · rw [hww2, hww_h1, hc_ww]; exact hww1_ne0
  · rw [hww2, hww_h1, hc_ww]; exact hww1_arm
  · rw [hww2, hww_h1, hc_ww]; exact hww1_wt
  · rw [hww2, hww_h1, hc_ww]; exact hww1_gt
  · rw [hww2, hww_h1, hc_ww]; exact hwakePost.late
  · rw [hww2, hww_h1, hc_ww]; exact hww1_clr
  · intro hag hd he; rw [hnow_nil2 he, hnow_nil1 hd, (hag_nil hag).1]
  · intro hne
    by_cases he : es = []
    · rw [hnow_nil2 he]
      by_cases hd : ds = []
      · have hag : ag ≠ [] := by
          rcases hne with h | h | h
          · exact h
          · exact absurd hd h
          · exact absurd he h
        rw [hnow_nil1 hd]; exact hag_cons hag
      · rw [hnow_cons1 hd]
    · rw [hnow_cons2 he]; exact ht1
  · rw [hactive]; exact hact2
  · have : h1.icmp.len.val + ds.length = h0c.icmp.len.val := hlen_h1
    have h2 : s2.host.icmp.len.val ≤ h1.icmp.len.val + es.length := hlen2
    rw [hc_icmp] at this
    omega
  · intro drops expiries
    have q1_eq : q1 = qa := runs_nil_eq hruns1 (by simp [drops])
    have q2_eq : q2 = q1 := runs_nil_eq hruns2 expiries
    rw [q2_eq, q1_eq]
    have projected := congrArg Whole.State.owed hqa_shape
    exact projected
  · intro kr hkr; rw [← hq1reasm]; exact hsub2 kr hkr
  · intro hlt
    rw [← ht1] at hlt ⊢
    exact hearl2 hlt
  · intro hle
    rw [← ht1] at hle
    exact hexpPost.earliest_late hle
  · intro hle hlt hdl
    rw [hactive]
    exact hprog2 (by rw [ht1]; exact hle) (by rw [ht1]; exact hlt)
      (hdl.imp id (fun hdl kr hkr => hdl kr (by rw [← hq1reasm]; exact hkr)))
  · rw [List.append_assoc]; exact runs_append hruns_ag (runs_append hruns1 hruns2)
  · intro e he
    rcases List.mem_append.mp he with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hag_io e h
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h
        exact ⟨(IpLayerFrontFitting.outTooBig_io _ _ _ f).below, (IpLayerFrontFitting.outTooBig_io _ _ _ f).above,
          (IpLayerFrontFitting.outTooBig_io _ _ _ f).up, (IpLayerFrontFitting.outTooBig_io _ _ _ f).down, (IpLayerFrontFitting.outTooBig_io _ _ _ f).time⟩
    · obtain ⟨h1', h2', h3', h4', h5'⟩ := hio2 e h
      exact ⟨h1', h2', h3', h4', by rw [h5']; exact congrArg some ht1⟩
  · intro ho hdn hleft
    have hq2 := hnone_nil ho hdn
    rw [hx] at hq2
    have hq1nil : q1.owed = [] := (List.append_eq_nil_iff.mp hq2).1
    have hleft_c : IpLayerFrontFitting.LeftOwed mem h0c (callNow now) := by
      rw [hc_eq]
      exact IpLayerFrontFitting.leftOwed_clock mem s.host ww1 h0c.now (callNow now) hc_max hleft
    have hpos := hsettlePost.left hleft_c
    have hlen := hinv1.owed.frames_len
    rw [hq1nil] at hlen
    change 0 = h1.icmp.len.val at hlen
    omega
  · intro hq2; exact ho_empty (hnil_o hq2)
  · intro f rest hq2 hdn
    obtain ⟨hd, hsome, hl, _, hnh, hby, htos, hleast⟩ := hcons_o f rest hq2
    rw [← ho_live hdn] at hsome
    have hfmem : f ∈ q2.owed := by rw [hq2]; exact List.mem_cons_self
    have hflen : f.bytes.length ≤ c.mtu.val := (hinv2.owedOk f hfmem).1
    refine ⟨hd, hsome, hl, by omega, hnh, hby, htos, hleast, fun h6 => ?_⟩
    cases hq1o : q1.owed with
    | nil =>
      rw [hq1o, List.nil_append] at hx
      have hfx : f ∈ x := by rw [← hx, hq2]; exact List.mem_cons_self
      have h1280 := hxs f hfx
      exact fitsCurrentLink6 (q := q2) (k := Whole.key6 f.bytes) rfl hinv2.paths.2.1
        (by omega) hinv2.pmax.mtu6_floor hinv2.pmax.mtu6_le
    | cons f1 r1 =>
      rw [hq1o, List.cons_append, hq2] at hx
      injection hx with hf1 _
      subst hf1
      have unchanged : q2.linkMtu6 = q1.linkMtu6 := by
        apply IpLayerRuns.runs_linkMtu_frame hruns2
        intro parameters present
        have noInput := (hio2 (.linkMtu parameters) present).1
        simp [Whole.whole, Machines.Rfc.ofSteps] at noInput
      have sameCapacity := IpLayerRuns.runs_pmtu6Slots_frame hruns2
      simpa only [hpaths2, Whole.State.cfg6, HostConfig.withLinkMtu6, unchanged, sameCapacity] using
        hfits1 f r1 hq1o h6
  · intro kr hkr
    rw [← ht1]
    exact hndue2 kr hkr

/-- When `Ip.prepare` answers nothing, no message is owed or the first is deferred. It holds of every
state, with no invariant asked. -/
theorem ip_prepare_none {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (none, s')) :
    s'.host.icmp.len.val = 0 ∨ DeferredNow s' now := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
  rw [call_time_eq, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨aged, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨front, asked, run⟩ := Library.bind_ok_inv run
  cases front with
  | none => cases Library.ok_inj run; exact .inl (front_none_len asked)
  | some unit =>
    refine .inr ?_
    obtain ⟨eff, clock, run⟩ := Library.bind_ok_inv run
    cases waits : aged.retry with
    | none =>
      simp only [waits] at run
      split at run
      · rename_i off
        cases Library.ok_inj run
        exact .inr (by rw [off, ← Library.ok_inj clock, core.cmp.impls.OrdU64.max_val])
      · cases Library.ok_inj run
    | some waiting =>
      obtain ⟨hop, retry⟩ := waiting
      have held : aged.retry ≠ none := by rw [waits]; exact Option.some_ne_none _
      simp only [waits] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases retry with
        | At _ =>
          dsimp only at run
          split at run
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
          · cases Library.ok_inj run; exact .inl held
        | OnLowerProgress => cases Library.ok_inj run; exact .inl held
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run

/-- `ip_prepare_out` read at a known answer `o` and state `s'` of `Ip.prepare`. -/
theorem ip_prepare_spec_at
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    {o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s')) :
    ∃ q' ag ds es, PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es := by
  obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s q now hinv hinv6 hunfq
  have hP := P.post.prepare_eq
  rw [hprep, Result.ok.injEq, Prod.mk.injEq] at hP
  obtain ⟨rfl, rfl⟩ := hP
  exact ⟨P.q', P.ag, P.ds, P.es, P.post⟩

/-- `Ip.prepare` (the statement `stack` reads) from `s` and the records `q` at `now`, leaving `s'` and the
records `q'`. Its events are the ageing `ag` of the learned estimates when one is learned, the drops `ds` (`outTooBig`, the longest outgrown
prefix of `q.owed`) and then the reassembly expiry events `es`, all at
`max (callNow now) s.host.now` and taking and giving nothing. It keeps the invariants,
moves the clock to that time exactly when it made events, and makes
`activeSlots` progress when a deadline is due and the queue had room. The
answer `o` is the header of the message at the head of `q'.owed`, which fits
its path when no retry or deferral blocks it. With no answer and no deferral,
nothing that fits remains owed. No reassembly deadline remains due. -/
theorem ip_prepare_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) :
    ∃ o s' q', ∃ ag : List Whole.Ev, ∃ ds : List StackBoundary.Frame, ∃ es : List Whole.Ev,
      PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es := by
  obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s q now hinv hinv6 hunfq
  exact ⟨P.o, P.s', P.q', P.ag, P.ds, P.es, P.post⟩


end IpLayerExpire

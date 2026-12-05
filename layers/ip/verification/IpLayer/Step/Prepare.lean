import IpLayer.Lemmas.Prepare

/-! # `Ip.prepare`: the owed queue settled, then reassembly expiry

This file: `PreparePost`, `PrepareOut`, `ip_prepare_out`, `ip_prepare_spec_at`, `ip_prepare_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerExpire

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

/-- The facts `ip_prepare_out` gives about `Ip.prepare` from `s` and `q` at `now`, answering `o` and leaving
`s'` and `q'`, with the events `ds` and `es`. -/
structure PreparePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q' : Whole.State)
    (ds : List StackBoundary.Frame) (es : List Whole.Ev) : Prop where
  prepare_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s')
  inv : IpInv mem c e4 e6 g4 g6 s' q'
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
  /-- A wake-up that came due is cleared. -/
  want_clear : s.host.want_wake ≠ 0#u64 → s.host.want_wake ≠ core.num.U64.MAX →
        s.host.want_wake.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
        s'.host.want_wake = core.num.U64.MAX
  count_eq : s'.host.icmp.count = s.host.icmp.count
  /-- With no events the clock stays. -/
  now_idle : ds = [] → es = [] → s'.host.now = s.host.now
  /-- With events the clock moves to the call's time. -/
  now_moved : ds ≠ [] ∨ es ≠ [] → s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  /-- Each expiry event frees one reassembly slot. -/
  active_eq : activeSlots mem s' + es.length = activeSlots mem s
  /-- Each drop takes one frame off the owed queue; each expiry may add one. -/
  owed_len_le : s'.host.icmp.len.val + ds.length ≤ s.host.icmp.len.val + es.length
  reasm_sub : ∀ kr ∈ q'.reasm, kr ∈ q.reasm
  earliest_gt : max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1 →
        max (min now.val (U64.max - 1)) s.host.now.val < s'.reasm.earliest.val
  /-- With a deadline due and the clock in range, a slot is freed. -/
  progress : s.reasm.earliest.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
        max (min now.val (U64.max - 1)) s.host.now.val < U64.max →
        (∀ kr ∈ q.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
        activeSlots mem s' < activeSlots mem s
  /-- The drops and then the expiries run from `q` to `q'`. -/
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es) q'
  /-- The events take and give nothing and are at the call's time. -/
  silent : ∀ e ∈ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es,
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some (max (min now.val (U64.max - 1)) s.host.now.val)
  /-- No answer: what was owed settles to nothing. -/
  none_outgrown : o = none → q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths) = []
  owed_nil_none : q'.owed = [] → o = none
  none_owed_nil : o = none → q'.owed = []
  /-- The answer is the header of the first owed frame, which fits its path. -/
  front : ∀ f rest, q'.owed = f :: rest →
        ∃ hd, o = some hd ∧ hd.len.val = f.bytes.length ∧ hd.len.val ≤ c.mtu.val ∧
          addrOf hd.requested.next_hop = f.nextHop ∧
          hd.requested.bytes.val = f.bytes.length ∧
          hd.requested.tos.val = f.tos ∧ hd.least.val = 0 ∧
          (decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
            f.bytes.length ≤ min (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
              (q'.paths.sendLimit (q'.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)))
  /-- No reassembly left is due at the call's time. -/
  not_due : ∀ kr ∈ q'.reasm, max (min now.val (U64.max - 1)) s.host.now.val < kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1

/-- What `Ip.prepare` answers and leaves, with the facts `PreparePost` states about them. -/
structure PrepareOut
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64) : Type where
  o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
  s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb
  q' : Whole.State
  ds : List StackBoundary.Frame
  es : List Whole.Ev
  post : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ds es

/-- `Ip.prepare` from `s` and the records `q` at `now`, leaving `s'` and the
records `q'`. Its events are the drops `ds` (`outTooBig`, the longest outgrown
prefix of `q.owed`) and then the reassembly expiry events `es`, all at
`max (callNow now) s.host.now` and taking and giving nothing. It keeps the invariants,
moves the clock to that time exactly when it made events, and makes
`activeSlots` progress when a deadline is due and the queue had room. The
answer `o` is the header of the message at the head of `q'.owed`, which fits
its path; with no answer nothing that fits was owed (`q.owed` settles to
nothing) and no reassembly deadline is due. -/
theorem ip_prepare_out
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) :
    Nonempty (PrepareOut mem c e4 e6 g4 g6 s q now) := by
  have hnow_lt := hinv.limitNow.2
  have hn_le : (callNow now).val ≤ U64.max - 1 := by rw [callNow_val]; omega
  have hmin : min (callNow now).val (U64.max - 1) = (callNow now).val := Nat.min_eq_left hn_le
  obtain ⟨ww1, hwakePost⟩ :=
    prepare_want_wake_spec s.host.want_wake (callNow now) s.host.now
  have hww_step := hwakePost.run; have hww1_ne0 := hwakePost.ne_zero
  have hww1_arm := hwakePost.ne_max; have hww1_wt := hwakePost.weight_le
  have hww1_gt := hwakePost.after_now; have hww1_clr := hwakePost.passed
  let h0 : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with want_wake := ww1 }
  have hinv0 : IpInv mem c e4 e6 g4 g6 { s with host := h0 } q :=
    { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk, pmax := hinv.pmax,
      addr4 := hinv.addr4, addr6 := hinv.addr6, groups4 := hinv.groups4, groups6 := hinv.groups6,
      last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
      reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok, owed := hinv.owed,
      icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize, owedOk := hinv.owedOk,
      limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
      sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone,
      defaults := hinv.defaults, frozen := hinv.frozen_of rfl rfl rfl rfl rfl, sound := hinv.sound,
      v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
  have hr46z : (s.host.routes4_len ||| s.host.routes6_len) = 0#usize := by
    rw [hinv.defaults.2.1, hinv.defaults.2.2]; decide
  have hprep_body :
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      (do
        let h1 ← if h0.icmp.len != 0#usize then Host.settle_owed mem h0 (callNow now) else ok h0
        let self1 ←
          if s.reasm.earliest != core.num.U64.MAX then do
            let eff ← if (callNow now) > h1.now then ok (callNow now) else ok h1.now
            let i2 ← reasm.Reassembly.wake mem s.reasm
            if i2 <= eff then Ip.expire mem { s with host := h1 } eff
            else ok { s with host := h1 }
          else ok { s with host := h1 }
        let o ← icmp.Icmp.front mem self1.host.icmp
        ok (o, self1)) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [call_time_eq, bind_ok, hww_step, bind_ok]
    simp only [lift, hr46z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, h0]
  -- The settle part.
  obtain ⟨h1, q1, ds, hsettlePost⟩ := prepare_settle_part mem c e4 e6 g4 g6 s q (callNow now) h0 hinv0
  have hset := hsettlePost.run; have hinv1 := hsettlePost.inv; have hruns1 := hsettlePost.runs
  have hq1eq := hsettlePost.state_eq; have hq1rest := hsettlePost.rest
  have hww_h1 := hsettlePost.want_wake_eq; have hcnt_h1 := hsettlePost.icmp_count_eq
  have hlen_h1 := hsettlePost.icmp_len; have hnow_nil1 := hsettlePost.now_kept
  have hnow_cons1 := hsettlePost.now_eq; have hfits1 := hsettlePost.fits
  rw [hmin] at hruns1 hnow_cons1
  have hq1reasm : q1.reasm = q.reasm := by rw [hq1eq]
  have hinv6_1 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm := by rw [hq1reasm]; exact hinv6
  have ht1 : max (callNow now).val h1.now.val = max (callNow now).val s.host.now.val := by
    by_cases hd : ds = []
    · rw [hnow_nil1 hd]
    · rw [hnow_cons1 hd]; exact Nat.max_eq_right (Nat.le_max_left _ _)
  -- The expiry part.
  obtain ⟨s2, q2, es, hexpPost⟩ :=
    prepare_expire_part mem c e4 e6 g4 g6 { s with host := h1 } q1 (callNow now) hinv1 hinv6_1
      (by rw [hq1reasm]; exact hunfq) (by rw [ht1]; omega)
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
  obtain ⟨o, hfront, hnil_o, hcons_o⟩ := front_spec mem s2.host.icmp q2.owed hinv2.owed
  have hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now =
      ok (o, s2) := by
    rw [hprep_body, hset, bind_ok, hexp', bind_ok, hfront, bind_ok]
  obtain ⟨⟨x, hx, hxs⟩, hpaths2⟩ := hgrow2
  have hnone_nil : o = none → q2.owed = [] := by
    intro ho
    cases hq2 : q2.owed with
    | nil => rfl
    | cons f rest =>
      obtain ⟨hd, hsome, _⟩ := hcons_o f rest hq2
      rw [ho] at hsome; cases hsome
  have hcnt_s2 : s2.host.icmp.count = s.host.icmp.count := hcnt2.trans hcnt_h1
  refine ⟨{
    o := o, s' := s2, q' := q2, ds := ds, es := es,
    post := {
      prepare_eq := hprep, inv := hinv2, v6_inv := hinv6_2, want_ne_zero := ?_, want_arm := ?_,
      want_weight := ?_, want_gt := ?_, want_clear := ?_, count_eq := hcnt_s2, now_idle := ?_,
      now_moved := ?_, active_eq := hact2, owed_len_le := ?_, reasm_sub := ?_, earliest_gt := ?_,
      progress := ?_, runs := ?_, silent := ?_, none_outgrown := ?_,
      owed_nil_none := hnil_o, none_owed_nil := hnone_nil, front := ?_, not_due := ?_ } }⟩
  all_goals try rw [← callNow_val]
  · rw [hww2, hww_h1]; exact hww1_ne0
  · rw [hww2, hww_h1]; exact hww1_arm
  · rw [hww2, hww_h1]; exact hww1_wt
  · rw [hww2, hww_h1]; exact hww1_gt
  · rw [hww2, hww_h1]; exact hww1_clr
  · intro hd he; rw [hnow_nil2 he]; exact hnow_nil1 hd
  · intro hne
    by_cases he : es = []
    · have hd : ds ≠ [] := hne.resolve_right (fun h => h he)
      rw [hnow_nil2 he]; exact hnow_cons1 hd
    · rw [hnow_cons2 he]; exact ht1
  · have : h1.icmp.len.val + ds.length = s.host.icmp.len.val := hlen_h1
    have h2 : s2.host.icmp.len.val ≤ h1.icmp.len.val + es.length := hlen2
    omega
  · intro kr hkr; rw [← hq1reasm]; exact hsub2 kr hkr
  · intro hlt
    rw [← ht1] at hlt ⊢
    exact hearl2 hlt
  · intro hle hlt hdl
    exact hprog2 (by rw [ht1]; exact hle) (by rw [ht1]; exact hlt)
      (fun kr hkr => hdl kr (by rw [← hq1reasm]; exact hkr))
  · exact runs_append hruns1 hruns2
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h
      exact ⟨(IpLayerFrontFitting.outTooBig_io _ _ _ f).below, (IpLayerFrontFitting.outTooBig_io _ _ _ f).above,
        (IpLayerFrontFitting.outTooBig_io _ _ _ f).up, (IpLayerFrontFitting.outTooBig_io _ _ _ f).down, (IpLayerFrontFitting.outTooBig_io _ _ _ f).time⟩
    · obtain ⟨h1', h2', h3', h4', h5'⟩ := hio2 e h
      exact ⟨h1', h2', h3', h4', by rw [h5']; exact congrArg some ht1⟩
  · intro ho
    have hq2 := hnone_nil ho
    rw [hx] at hq2
    rw [← hq1rest]; exact (List.append_eq_nil_iff.mp hq2).1
  · intro f rest hq2
    obtain ⟨hd, hsome, hl, _, hnh, hby, htos, hleast⟩ := hcons_o f rest hq2
    have hfmem : f ∈ q2.owed := by rw [hq2]; exact List.mem_cons_self
    have hflen : f.bytes.length ≤ c.mtu.val := (hinv2.owedOk f hfmem).1
    refine ⟨hd, hsome, hl, by omega, hnh, hby, htos, hleast, fun h6 => ?_⟩
    cases hq1o : q1.owed with
    | nil =>
      rw [hq1o, List.nil_append] at hx
      have hfx : f ∈ x := by rw [← hx, hq2]; exact List.mem_cons_self
      have h1280 := hxs f hfx
      exact fitsCurrentLink6 (q := q2) (k := Whole.key6 f.bytes) rfl hinv2.paths
        (by omega) hinv2.pmax.2.2.2.1 hinv2.pmax.2.2.2.2
    | cons f1 r1 =>
      rw [hq1o, List.cons_append, hq2] at hx
      injection hx with hf1 _
      subst hf1
      have unchanged : q2.linkMtu6 = q1.linkMtu6 := by
        apply IpLayerRuns.runs_linkMtu_frame hruns2
        intro parameters present
        have noInput := (hio2 (.linkMtu parameters) present).1
        simp [Whole.whole, Machines.Rfc.ofSteps] at noInput
      simpa only [hpaths2, Whole.State.cfg6, HostConfig.withLinkMtu6, unchanged] using
        hfits1 f r1 hq1o h6
  · intro kr hkr
    rw [← ht1]
    exact hndue2 kr hkr

/-- `ip_prepare_out` read at a known answer `o` and state `s'` of `Ip.prepare`. -/
theorem ip_prepare_spec_at
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    {o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb}
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s')) :
    ∃ q' ds es, PreparePost mem c e4 e6 g4 g6 s q now o s' q' ds es := by
  obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s q now hinv hinv6 hunfq
  have hP := P.post.prepare_eq
  rw [hprep, Result.ok.injEq, Prod.mk.injEq] at hP
  obtain ⟨rfl, rfl⟩ := hP
  exact ⟨P.q', P.ds, P.es, P.post⟩

/-- `Ip.prepare` (the statement `net` and `stack` read; `ip_prepare_out` names its facts) from `s` and the records `q` at `now`, leaving `s'` and the
records `q'`. Its events are the drops `ds` (`outTooBig`, the longest outgrown
prefix of `q.owed`) and then the reassembly expiry events `es`, all at
`max (callNow now) s.host.now` and taking and giving nothing. It keeps the invariants,
moves the clock to that time exactly when it made events, and makes
`activeSlots` progress when a deadline is due and the queue had room. The
answer `o` is the header of the message at the head of `q'.owed`, which fits
its path; with no answer nothing that fits was owed (`q.owed` settles to
nothing) and no reassembly deadline is due. -/
theorem ip_prepare_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) :
    ∃ o s' q', ∃ ds : List StackBoundary.Frame, ∃ es : List Whole.Ev,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s') ∧
      IpInv mem c e4 e6 g4 g6 s' q' ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm ∧
      s'.host.want_wake ≠ 0#u64 ∧
      ((s.host.want_wake = 0#u64 ∨
        (s.host.want_wake ≠ core.num.U64.MAX ∧ max (min now.val (U64.max - 1)) s.host.now.val < s.host.want_wake.val)) →
        s'.host.want_wake ≠ core.num.U64.MAX) ∧
      wantWeight s'.host.want_wake ≤ wantWeight s.host.want_wake ∧
      (max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1 → max (min now.val (U64.max - 1)) s.host.now.val < s'.host.want_wake.val) ∧
      (s.host.want_wake ≠ 0#u64 → s.host.want_wake ≠ core.num.U64.MAX →
        s.host.want_wake.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
        s'.host.want_wake = core.num.U64.MAX) ∧
      s'.host.icmp.count = s.host.icmp.count ∧
      (ds = [] → es = [] → s'.host.now = s.host.now) ∧
      (ds ≠ [] ∨ es ≠ [] → s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val) ∧
      activeSlots mem s' + es.length = activeSlots mem s ∧
      s'.host.icmp.len.val + ds.length ≤ s.host.icmp.len.val + es.length ∧
      (∀ kr ∈ q'.reasm, kr ∈ q.reasm) ∧
      (max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1 →
        max (min now.val (U64.max - 1)) s.host.now.val < s'.reasm.earliest.val) ∧
      (s.reasm.earliest.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
        max (min now.val (U64.max - 1)) s.host.now.val < U64.max →
        (∀ kr ∈ q.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
        activeSlots mem s' < activeSlots mem s) ∧
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es) q' ∧
      (∀ e ∈ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es,
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some (max (min now.val (U64.max - 1)) s.host.now.val)) ∧
      (o = none → q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths) = []) ∧
      (q'.owed = [] → o = none) ∧
      (o = none → q'.owed = []) ∧
      (∀ f rest, q'.owed = f :: rest →
        ∃ hd, o = some hd ∧ hd.len.val = f.bytes.length ∧ hd.len.val ≤ c.mtu.val ∧
          addrOf hd.requested.next_hop = f.nextHop ∧
          hd.requested.bytes.val = f.bytes.length ∧
          hd.requested.tos.val = f.tos ∧ hd.least.val = 0 ∧
          (decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
            f.bytes.length ≤ min (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
              (q'.paths.sendLimit (q'.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)))) ∧
      (∀ kr ∈ q'.reasm, max (min now.val (U64.max - 1)) s.host.now.val < kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1) := by
  obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s q now hinv hinv6 hunfq
  exact ⟨P.o, P.s', P.q', P.ds, P.es, P.post.prepare_eq, P.post.inv, P.post.v6_inv, P.post.want_ne_zero, P.post.want_arm, P.post.want_weight, P.post.want_gt, P.post.want_clear, P.post.count_eq, P.post.now_idle, P.post.now_moved, P.post.active_eq, P.post.owed_len_le, P.post.reasm_sub, P.post.earliest_gt, P.post.progress, P.post.runs, P.post.silent, P.post.none_outgrown, P.post.owed_nil_none, P.post.none_owed_nil, P.post.front, P.post.not_due⟩

end IpLayerExpire

import IpLayer.Lemmas.FrontFittingLoop
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.PmtuReads
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # Settling the owed ICMP messages against their paths (`Host.settle_owed`)

`Host.settle_owed` drops every head owed ICMP message that is IPv6 and longer
than its path now allows (a Packet Too Big lowered the path's PMTU since the
message was owed, RFC 8201 4: "The node must reduce the size of the packets it
is sending along the path"), each drop being a `Whole.Step.outTooBig`, and
ticks the host clock when it dropped any, so the message left at the head
fits. `Ip.prepare` settles before it expires reassembly, and every arrival
that is left untaken because of the queue settles it first.

* `outgrown`: the frames that are dropped; the drops are exactly the longest
  outgrown prefix of the owed queue (`Fitted.rest`);
* `Fitted`: what the drops leave (records, invariant, ring length, the head
  that fits);
* `front_fitting_loop_spec`, `settle_owed_spec`;
* `settled_append_ne_nil`: a queue whose settled rest is non-empty keeps a
  non-empty settled rest when more messages are owed behind it (so `prepare`
  answers after an arrival left a message owed). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ipInv_with_now
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (now' : U64) (hge : s.host.now.val ≤ now'.val)
    (hlt : now'.val < U64.max) :
    IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := now' } } q :=
  IpInvFrame.inv_frame hinv [.now] []
      (by ip_frame_same)
      (by ip_frame_same)
      (by
        ip_frame_rest
        case limitLeNow => exact Nat.le_trans hinv.limitLeNow hge
        case nowBelowMax => exact hlt
        case agedLe => exact Nat.le_trans hinv.agedLe hge)

end IpLayerV4

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- An owed frame that can never go on the paths `paths`: IPv6 and longer than
its path allows (`Whole.Step.outTooBig` drops it). -/
def outgrown (hc : HostConfig) (paths : HostPaths) (f : StackBoundary.Frame) : Bool :=
  decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) &&
    decide (min hc.mtu6 (paths.sendLimit hc (Whole.key6 f.bytes)) < f.bytes.length)

/-- A frame that is not outgrown fits its path when it is IPv6 (what `emit`
needs to send it). -/
theorem fits_of_not_outgrown {hc : HostConfig} {paths : HostPaths} {f : StackBoundary.Frame}
    (h : outgrown hc paths f = false) :
    decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ min hc.mtu6 (paths.sendLimit hc (Whole.key6 f.bytes)) := by
  intro h6
  unfold outgrown at h
  rw [h6, Bool.true_and, decide_eq_false_iff_not] at h
  omega

/-- What an `outTooBig` drop of `f` at `t` does at the edges: it takes nothing, gives nothing,
and happens at `t`. -/
structure OutTooBigIo (hc : HostConfig) (ch : Choices) (t : Nat) (f : StackBoundary.Frame) : Prop where
  below : (Whole.wholeAnyIds4 (.fixed hc) ch).below (.outTooBig t f) = []
  above : (Whole.wholeAnyIds4 (.fixed hc) ch).above (.outTooBig t f) = []
  up : (Whole.wholeAnyIds4 (.fixed hc) ch).up (.outTooBig t f) = []
  down : (Whole.wholeAnyIds4 (.fixed hc) ch).down (.outTooBig t f) = []
  time : (Whole.wholeAnyIds4 (.fixed hc) ch).time (.outTooBig t f) = some t

/-- The events `prepare` and the arrivals make when they drop outgrown frames
take nothing, give nothing, and happen at `t`. -/
theorem outTooBig_io (hc : HostConfig) (ch : Choices) (t : Nat) (f : StackBoundary.Frame) :
    OutTooBigIo hc ch t f :=
  { below := rfl, above := rfl, up := rfl, down := rfl, time := rfl }

/-- A state that differs from `q` only in its owed queue differs from it at most in the owed queue
and the learned estimates (the IPv4 cache, the IPv6 path records and when they were last aged). -/
theorem owedAged_of_owed {q q0 : Whole.State} (h : q0 = { q with owed := q0.owed }) :
    q0 = { q with owed := q0.owed, pmtu4 := q0.pmtu4, paths := { q.paths with paths := q0.paths.paths },
                  aged := q0.aged } := by
  have e1 : q0.pmtu4 = q.pmtu4 := by rw [h]
  have e2 : q0.paths.paths = q.paths.paths := by rw [h]
  have e3 : q0.aged = q.aged := by rw [h]
  rw [e1, e2, e3]
  exact h

/-- Ageing the estimates of a state that differs from `q` only in its owed queue leaves one that
differs from `q` at most in the owed queue and the estimates. -/
theorem owedAged_of_age {q q1 qa : Whole.State} {t : Nat} (h1 : q1 = { q with owed := q1.owed })
    (ha : qa = { q1 with pmtu4 := qa.pmtu4, paths := { q1.paths with paths := qa.paths.paths }, aged := t }) :
    qa = { q with owed := qa.owed, pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths },
                  aged := qa.aged } := by
  have ho : qa.owed = q1.owed := by rw [ha]
  have ht : qa.aged = t := by rw [ha]
  rw [ho, ht]
  calc qa = { q1 with pmtu4 := qa.pmtu4, paths := { q1.paths with paths := qa.paths.paths }, aged := t } := ha
    _ = _ := by rw [h1]

/-- What dropping the outgrown head messages `ds` at `t` logs and leaves, ahead of an arrival's own
event, possibly followed by the silent `age` events `ag` at `t` (an arrival that ticks the clock
and then reads the learned estimates): the `outTooBig` events and then `ag`, the related state
`(s1, q0)`; with no events the host is as it was, and the clock is at `t` when there are any. -/
structure SettleDrops
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q q0 : Whole.State) (pre : List Whole.Ev)
    (ds : List StackBoundary.Frame) (ag : List Whole.Ev) : Prop where
  pre_eq : pre = ds.map (Whole.Ev.outTooBig t) ++ ag
  ag_io : ∀ e ∈ ag,
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t
  /-- They touch no counter of IPv4 Identifications. -/
  ag_silent : ∀ e ∈ ag, e.Silent4
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) pre q0
  state_eq : q0 = { q with owed := q0.owed, pmtu4 := q0.pmtu4, paths := { q.paths with paths := q0.paths.paths }, aged := q0.aged }
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  host_only : ∃ h1, s1 = { s with host := h1 }
  limit_last : s1.host.limit.last = s.host.limit.last
  ident4_eq : s1.host.ident4 = s.host.ident4
  none_dropped : pre = [] → s1 = s
  now_eq : pre ≠ [] → s1.host.now.val = t

/-- The run of the events with the counters of IPv4 Identifications, which stay. -/
theorem SettleDrops.ids {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat} {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q q0 : Whole.State} {pre : List Whole.Ev} {ds : List StackBoundary.Frame} {ag : List Whole.Ev}
    (drops : SettleDrops mem c e4 e6 g4 g6 t s s1 q q0 pre ds ag) (late : s.host.now.val ≤ t) :
    IpLayerId4.IdsRun (hostOf c e4 e6 g4 g6) c q (IpLayerId4.hostIds s.host) pre q0 (IpLayerId4.hostIds s1.host) := by
  refine .silent drops.runs (fun e member => ?_) (IpLayerId4.hostIds_idle drops.ident4_eq ?_)
    fun none_ => by rw [drops.none_dropped none_]
  · rw [drops.pre_eq] at member
    rcases List.mem_append.mp member with dropped | aged
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp dropped
      trivial
    · exact drops.ag_silent e aged
  · by_cases none_ : pre = []
    · rw [drops.none_dropped none_]
    · exact late.trans (drops.now_eq none_).ge

/-- What an arrival logs ahead of its own event when it settles the owed queue first (`Host.settle_owed`)
and, when it then reads the learned estimates at its time, ages them (`SettleDrops`). -/
def SettlePre
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q q0 : Whole.State) (pre : List Whole.Ev) : Prop :=
  ∃ (ds : List StackBoundary.Frame) (ag : List Whole.Ev), SettleDrops mem c e4 e6 g4 g6 t s s1 q q0 pre ds ag

/-- No event before the arrival's own. -/
theorem settlePre_nil
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    SettlePre mem c e4 e6 g4 g6 t s s q q [] :=
  ⟨[], [],
    { pre_eq := rfl, ag_io := fun _ h => (by cases h), ag_silent := fun _ h => (by cases h), runs := .nil rfl,
      state_eq := owedAged_of_owed rfl, inv := hinv, host_only := ⟨s.host, rfl⟩, limit_last := rfl, ident4_eq := rfl,
      none_dropped := fun _ => rfl, now_eq := fun h => absurd rfl h }⟩

/-- The drops `ds` from `q` to `q1`, then one silent `age` event `ev` at `t` to `qa`, after which the
host `h1` has its clock at `t`. -/
theorem settlePre_aged
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q1 qa : Whole.State} {ds : List StackBoundary.Frame}
    {h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ev : Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
      (ds.map (Whole.Ev.outTooBig t)) q1)
    (h1eq : q1 = { q with owed := q1.owed })
    (step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 ev qa)
    (io : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t)
    (shape : qa = { q1 with pmtu4 := qa.pmtu4, paths := { q1.paths with paths := qa.paths.paths }, aged := t })
    (inv : IpInv mem c e4 e6 g4 g6 { s with host := h1 } qa)
    (silent : ev.Silent4) (limit : h1.limit.last = s.host.limit.last) (counters : h1.ident4 = s.host.ident4)
    (clock : h1.now.val = t) :
    SettlePre mem c e4 e6 g4 g6 t s { s with host := h1 } q qa (ds.map (Whole.Ev.outTooBig t) ++ [ev]) :=
  ⟨ds, [ev],
    { pre_eq := rfl,
      ag_io := fun e he => (by simp only [List.mem_singleton] at he; subst he; exact io),
      ag_silent := List.forall_mem_singleton.mpr silent,
      runs := Machines.Rfc.Runs.snoc runs step, state_eq := owedAged_of_age h1eq shape, inv := inv,
      host_only := ⟨h1, rfl⟩, limit_last := limit, ident4_eq := counters, none_dropped := fun h => absurd h (by simp),
      now_eq := fun _ => clock }⟩

/-- What `Icmp.front_fitting_loop` leaves from `s` and the records `q` at time `t`: the head frames
`drops`, each outgrown, are dropped, each an `outTooBig` event, leaving the records `q'` (only
`owed` changes) and the ring `i'`. -/
structure Settled
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (t : Nat)
    (i' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State)
    (drops : List StackBoundary.Frame) : Prop where
  owedEq : q.owed = drops ++ q'.owed
  dropsOutgrown : ∀ f ∈ drops, outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true
  stateEq : q' = { q with owed := q'.owed }
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig t)) q'
  inv : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := i' } } q'
  count : i'.count = s.host.icmp.count
  len : i'.len.val + drops.length = s.host.icmp.len.val
  same : drops = [] → i' = s.host.icmp

/-- When the limits are read at the clock the estimates of `q` were aged to: exactly the longest
outgrown prefix of the owed queue went, and the head frame left (if any) fits its path. -/
structure FitRest (hc : HostConfig) (q q' : Whole.State) : Prop where
  rest : q'.owed = q.owed.dropWhile (outgrown (q.cfg6 hc) q.paths)
  fits : ∀ f rest, q'.owed = f :: rest →
    decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ min (q'.cfg6 hc).mtu6 (q'.paths.sendLimit (q'.cfg6 hc) (Whole.key6 f.bytes))

/-- What `Icmp.front_fitting_loop` answers: the head `o` and the ring `i'` left after the
drops `drops`, `Settled`, and `FitRest` when the limits are read exactly (`exact`). -/
structure FrontFittingLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (active : Slice Pmtu6)
    (nowArg expiryArg : U64) (exact : Prop) where
  head : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
  ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
  state : Whole.State
  drops : List StackBoundary.Frame
  run : icmp.Icmp.front_fitting_loop mem s.host.icmp active s.host.payload_max.2 nowArg expiryArg =
    ok (head, ring.queue, ring.bytes, ring.count, ring.size, ring.start, ring.len)
  settled : Settled mem c e4 e6 g4 g6 s q t ring state drops
  fitted : exact → FitRest (hostOf c e4 e6 g4 g6) q state

/-- `Icmp.front_fitting_loop` from `s` and the records `q`, reading each IPv6 path's limit
(`path_payload6`) at least as large as the path's RFC limit in `q` (`reads`): every frame it drops
is outgrown (`outTooBig` at `t`). When the limits read are exactly the RFC ones (`exactly`), it
drops exactly the longest outgrown prefix, and the head left fits. -/
theorem front_fitting_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (active : Slice Pmtu6) (nowArg expiryArg : U64) (exact : Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (reads : ∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
        path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r ∧
        min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40)
    (exactly : exact → ∀ (d : U128) (src : List UInt8) (tos : Nat) (r : U32),
        path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r →
        r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩))) :
    Nonempty (FrontFittingLoopPost mem c e4 e6 g4 g6 t s q active nowArg expiryArg exact) := by
  obtain ⟨head, ring, gone, left, fitted⟩ := front_fitting_loop_drops (mem := mem) (paths := active) (now := nowArg)
    (expiry := expiryArg) (link := s.host.payload_max.2) (by have := hinv.pmax.payload6; omega) q.owed hinv.owed
  have parts := fitted.parts
  have within : ∀ f ∈ q.owed, f.bytes.length ≤ 65535 :=
    fun f member => (hinv.owedOk f member).1.trans hinv.cfgOk.mtu_le
  have long : ∀ f ∈ gone, outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true := by
    intro f member
    obtain ⟨whole, version, limit, ⟨destination, to_, limited⟩, over⟩ := fitted.long f member
    obtain ⟨_, again, most⟩ := reads destination (source6 f.bytes) (trafficClass6 f.bytes)
    cases Library.ok_inj (again.symm.trans limited)
    rw [← to_] at most
    have small := within f (by rw [parts]; exact List.mem_append_left _ member)
    simp only [outgrown, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨whole, version⟩, (min_lt_iff.mp (most.trans_lt over)).resolve_left (by omega)⟩
  let state : Whole.State := { q with owed := left }
  exact ⟨{
    head, ring, state, drops := gone, run := fitted.run
    settled :=
      { owedEq := parts, dropsOutgrown := long, stateEq := rfl
        runs := by
          have run := drops_run (S := Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
            (fun owed => { q with owed }) (Whole.Ev.outTooBig t) left gone fun f member rest => by
              have big := long f member
              simp only [outgrown, Bool.and_eq_true, decide_eq_true_eq] at big
              exact StepOutTooBigFacts.step (rest := rest)
                { owed_head := rfl, is_ipv6 := decide_eq_true big.1, too_big := big.2, state_eq := rfl }
          rwa [← parts] at run
        inv := IpInvFrame.inv_frame hinv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen] [.owed]
          (by ip_frame_same [fitted.count, fitted.size]) (by ip_frame_same) (by
            ip_frame_rest
            case owed => exact fitted.owes
            case owedOk => exact fun f member => hinv.owedOk f (by rw [parts]; exact List.mem_append_right _ member))
        count := fitted.count
        len := by
          have before := hinv.owed.frames_len
          have after := fitted.owes.frames_len
          rw [parts, List.length_append] at before
          omega
        same := fitted.same }
    fitted := fun here => by
      have stays : ∀ f rest, left = f :: rest → outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = false := by
        intro f rest same
        rw [Bool.eq_false_iff]
        intro big
        simp only [outgrown, Bool.and_eq_true, decide_eq_true_eq] at big
        obtain ⟨⟨whole, version⟩, big⟩ := big
        obtain ⟨limit, ⟨destination, to_, limited⟩, fits⟩ := fitted.fits f rest same whole version
        have most := exactly here destination (source6 f.bytes) (trafficClass6 f.bytes) limit limited
        rw [← to_] at most
        exact absurd (fits.trans (most.trans_le (min_le_right _ _))) (Nat.not_le.mpr big)
      refine { rest := ?_, fits := fun f rest same => fits_of_not_outgrown (stays f rest same) }
      change left = _
      rw [parts, List.dropWhile_append_of_pos long]
      cases left with
      | nil => rfl
      | cons f rest => rw [List.dropWhile_cons_of_neg (by simp [stays f rest rfl])] }⟩

/-- The owed queue, settled against the path limits read at `max now h.now` (`Host.settle_owed`),
still holds a message: `Icmp.front_fitting` leaves a non-empty ring. -/
def LeftOwed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) : Prop :=
  ∃ (entries active : Slice Pmtu6) (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
    (i : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
    mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h.pmtu6 = ok entries ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
      { «end» := IpLayerPmtu.owedCount h } = ok active ∧
    icmp.Icmp.front_fitting mem h.icmp active h.payload_max.2
      (core.cmp.impls.OrdU64.max now h.now, h.config.path_mtu_expiry_ms.2) = ok (o, i) ∧
    0 < i.len.val

/-- `LeftOwed` reads the clock only through `max now h.now`: a host with another wake time and a
clock that gives the same maximum leaves the same. -/
theorem leftOwed_clock (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w T now : U64)
    (same : max now.val T.val = max now.val h.now.val)
    (left : LeftOwed mem h now) : LeftOwed mem { h with want_wake := w, now := T } now := by
  obtain ⟨entries, active, o, i, h1, h2, h3, h4⟩ := left
  have hmax : core.cmp.impls.OrdU64.max now T = core.cmp.impls.OrdU64.max now h.now := by
    apply UScalar.eq_of_val_eq
    simp only [core.cmp.impls.OrdU64.max_val]
    exact same
  refine ⟨entries, active, o, i, h1, h2, ?_, h4⟩
  show icmp.Icmp.front_fitting mem h.icmp active h.payload_max.2
    (core.cmp.impls.OrdU64.max now T, h.config.path_mtu_expiry_ms.2) = ok (o, i)
  rw [hmax]; exact h3

/-- What `Host.settle_owed` leaves: the host with the ring `ring` and the clock `clock`, the ring
being what `Icmp.front_fitting` leaves of the host's (`ring_eq`), `Settled` for the drops `drops`
at `t`, `FitRest` when the limits are read at the clock the estimates were aged to (`exact`), the
clock ticked exactly when something was dropped, and the invariant kept. -/
structure SettleOwedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat) (exact : Prop) where
  ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
  clock : U64
  state : Whole.State
  drops : List StackBoundary.Frame
  run : Host.settle_owed mem s.host now = ok { s.host with icmp := ring, now := clock }
  ring_eq : ∃ (entries active : Slice Pmtu6)
      (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))),
    mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
      { «end» := IpLayerPmtu.owedCount s.host } = ok active ∧
    icmp.Icmp.front_fitting mem s.host.icmp active s.host.payload_max.2
      (core.cmp.impls.OrdU64.max now s.host.now, s.host.config.path_mtu_expiry_ms.2) = ok (o, ring)
  settled : Settled mem c e4 e6 g4 g6 s q t ring state drops
  fitted : exact → FitRest (hostOf c e4 e6 g4 g6) q state
  none_dropped : drops = [] → clock = s.host.now
  now_eq : drops ≠ [] → clock.val = max (min now.val (U64.max - 1)) s.host.now.val
  inv : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := ring, now := clock } } state

/-- A message left owed by `Host.settle_owed` is what `LeftOwed` names. -/
theorem SettleOwedPost.leftOwed
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64} {t : Nat} {exact : Prop}
    (P : SettleOwedPost mem c e4 e6 g4 g6 s q now t exact) (pos : 0 < P.ring.len.val) :
    LeftOwed mem s.host now := by
  obtain ⟨entries, active, o, h1, h2, h3⟩ := P.ring_eq
  exact ⟨entries, active, o, P.ring, h1, h2, h3, pos⟩

/-- When the owed queue settles to a message (`LeftOwed`), `Host.settle_owed` leaves it. -/
theorem SettleOwedPost.ring_pos
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64} {t : Nat} {exact : Prop}
    (P : SettleOwedPost mem c e4 e6 g4 g6 s q now t exact) (left : LeftOwed mem s.host now) :
    0 < P.ring.len.val := by
  obtain ⟨entries, active, o, i, h1, h2, h3, h4⟩ := left
  obtain ⟨entries', active', o', g1, g2, g3⟩ := P.ring_eq
  rw [h1, Result.ok.injEq] at g1; subst g1
  rw [h2, Result.ok.injEq] at g2; subst g2
  rw [h3, Result.ok.injEq, Prod.mk.injEq] at g3
  rw [← g3.2]; exact h4

/-- `Host.settle_owed` with its table and its ring read: the clock goes on when a message went. -/
theorem settle_owed_reads {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {entries active : Slice Pmtu6}
    {head : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    {next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (table : mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref host.pmtu6 = ok entries)
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
      { «end» := IpLayerPmtu.owedCount host } = ok active)
    (front : icmp.Icmp.front_fitting mem host.icmp active host.payload_max.2
      (core.cmp.impls.OrdU64.max now host.now, host.config.path_mtu_expiry_ms.2) = ok (head, next)) :
    Host.settle_owed mem host now =
      if next.len != host.icmp.len then (do
        let (_, host) ← Host.tick mem { host with icmp := next } now
        ok host)
      else ok { host with icmp := next } := by
  have picked : (if host.has_pmtu6 then ok (host.path_mtu_entries, host.path_mtu_entries.2)
      else ok (host.path_mtu_entries, 0#usize)) = ok (host.path_mtu_entries, IpLayerPmtu.owedCount host) := by
    unfold IpLayerPmtu.owedCount
    split <;> rfl
  unfold Host.settle_owed
  refine Eq.trans (congrArg (Std.bind · _) picked) ?_
  simp only [bind_ok, Std.uncurry_apply_pair, table, cut, lift]
  rcases sizes : host.payload_max with ⟨size4, size6⟩
  rcases times : host.config.path_mtu_expiry_ms with ⟨time4, time6⟩
  rw [sizes, times] at front
  simp only [Std.uncurry_apply_pair, front, bind_ok]

/-- `Host.settle_owed` at `now` from `s` and the records `q`, given the limits it reads are at
least the RFC ones (`reads`), and exactly them when `exact` holds. -/
private theorem settle_owed_core
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (exact : Prop)
    (limits : ∀ (entries : Slice Pmtu6), IpLayerPmtu.Pmtu6View mem s.host entries →
      ∀ (active : Slice Pmtu6),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
        { «end» := IpLayerPmtu.owedCount s.host } = ok active →
      (∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
        path_payload6 active s.host.payload_max.2 d (core.cmp.impls.OrdU64.max now s.host.now)
          s.host.config.path_mtu_expiry_ms.2 = ok r ∧
        min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40) ∧
      (exact → ∀ (d : U128) (src : List UInt8) (tos : Nat) (r : U32),
        path_payload6 active s.host.payload_max.2 d (core.cmp.impls.OrdU64.max now s.host.now)
          s.host.config.path_mtu_expiry_ms.2 = ok r →
        r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)))) :
    Nonempty (SettleOwedPost mem c e4 e6 g4 g6 s q now t exact) := by
  obtain ⟨entries, view, _, _, _⟩ := hinv.pmtu
  obtain ⟨active, read, _, _⟩ := IpLayerPmtu.owed_cache6_spec mem s.host entries view
  let nowArg := core.cmp.impls.OrdU64.max now s.host.now
  let expiryArg := s.host.config.path_mtu_expiry_ms.2
  obtain ⟨reads, exactly⟩ := limits entries view active read
  obtain ⟨hloopPost⟩ := front_fitting_loop_spec mem c e4 e6 g4 g6 t active nowArg expiryArg exact
    s q hinv reads exactly
  let o := hloopPost.head
  let i' := hloopPost.ring
  let q' := hloopPost.state
  let drops := hloopPost.drops
  have hloop := hloopPost.run
  have hft := hloopPost.settled
  have hff : icmp.Icmp.front_fitting mem s.host.icmp active s.host.payload_max.2 (nowArg, expiryArg) = ok (o, i') := by
    unfold icmp.Icmp.front_fitting
    simp only [Std.uncurry_apply_pair]
    rw [hloop, bind_ok]; rfl
  have hring : ∃ (entries active : Slice Pmtu6)
      (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))),
      mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
        { «end» := IpLayerPmtu.owedCount s.host } = ok active ∧
      icmp.Icmp.front_fitting mem s.host.icmp active s.host.payload_max.2
        (core.cmp.impls.OrdU64.max now s.host.now, s.host.config.path_mtu_expiry_ms.2) = ok (o, i') :=
    ⟨entries, active, o, view.read, read, hff⟩
  have hbody := settle_owed_reads view.read read hff
  by_cases hd : drops = []
  · have hsame : i'.len = s.host.icmp.len := congrArg icmp.Icmp.len (hft.same hd)
    refine ⟨{
      ring := i', clock := s.host.now, state := q', drops := drops
      run := ?_, ring_eq := hring, settled := hft, fitted := hloopPost.fitted,
      none_dropped := fun _ => rfl, now_eq := fun h => absurd hd h
      inv := ?_ }⟩
    · rw [hbody, hsame]; simp
    · exact hft.inv
  · have hne : (i'.len != s.host.icmp.len) = true := by
      have len := hft.len
      change i'.len.val + drops.length = s.host.icmp.len.val at len
      have hl : drops.length ≠ 0 := fun h => hd (List.eq_nil_of_length_eq_zero h)
      simp only [bne_iff_ne, ne_eq]
      intro he; rw [he] at len; omega
    obtain ⟨eff, h1, htickPost⟩ := host_tick_val mem { s.host with icmp := i' } now
    have htick := htickPost.run; have heff := htickPost.eff_val; have hh1 := htickPost.host_eq
    subst hh1
    have heff' : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [heff]; exact Nat.max_comm _ _
    refine ⟨{
      ring := i', clock := eff, state := q', drops := drops
      run := ?_, ring_eq := hring, settled := hft, fitted := hloopPost.fitted,
      none_dropped := fun h => absurd h hd, now_eq := fun _ => heff'
      inv := ?_ }⟩
    · rw [hbody, hne]
      simp only [↓reduceIte]
      rw [htick, bind_ok]
      rfl
    · have hge : s.host.now.val ≤ eff.val := by rw [heff']; exact Nat.le_max_right _ _
      exact IpLayerV4.ipInv_with_now hft.inv eff hge (by have := hinv.nowBelowMax; omega)

/-- `Host.settle_owed` at `now` from `s` and the records `q` whose learned estimates were aged to
the clock it reads them at (`max now s.host.now`, once one is learned): exactly the longest
outgrown prefix of the queue is dropped (`outTooBig` at `t`), the head left fits its path, the
host is left with the ring and its clock ticked to `max (callNow now) s.host.now` exactly when
something was dropped, and the invariant is kept. -/
theorem settle_owed_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (aged : s.host.has_pmtu6 = true → q.aged = max now.val s.host.now.val) :
    Nonempty (SettleOwedPost mem c e4 e6 g4 g6 s q now t True) := by
  refine settle_owed_core mem c e4 e6 g4 g6 s q now t hinv True ?_
  intro entries view active read
  have least : 68 ≤ c.mtu.val := (by decide : 68 ≤ 576).trans (hostOf_mtu4_ge_576 hinv.cfgOk).1
  have aged' : s.host.has_pmtu6 = true → q.aged = (core.cmp.impls.OrdU64.max now s.host.now).val := by
    intro h; rw [core.cmp.impls.OrdU64.max_val]; exact aged h
  refine ⟨fun d src tos => ?_, fun _ d src tos r hr => ?_⟩
  · obtain ⟨r, hr, hrv⟩ := owed_limit_at mem c e4 e6 g4 g6 s q hinv.pmtu hinv.pmax least entries view active read _ aged' d src tos
    exact ⟨r, hr, by omega⟩
  · obtain ⟨r', hr', hrv⟩ := owed_limit_at mem c e4 e6 g4 g6 s q hinv.pmtu hinv.pmax least entries view active read _ aged' d src tos
    rw [hr, Result.ok.injEq] at hr'; subst hr'; exact hrv

/-- `Host.settle_owed` at `now` from `s` and the records `q` `IpInv` relates, the limits read at
`max now s.host.now`, no earlier than the clock the estimates were aged to: every frame it drops
is outgrown in `q` (`outTooBig` at `t`); the host is left with the ring and its clock ticked to
`max (callNow now) s.host.now` exactly when something was dropped, and the invariant is kept. -/
theorem settle_owed_drops_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    Nonempty (SettleOwedPost mem c e4 e6 g4 g6 s q now t False) := by
  refine settle_owed_core mem c e4 e6 g4 g6 s q now t hinv False ?_
  intro entries view active read
  refine ⟨fun d src tos => ?_, fun h => h.elim⟩
  exact owed_limit_after mem c e4 e6 g4 g6 s q hinv.pmtu hinv.pmax
    ((by decide : 68 ≤ 576).trans (hostOf_mtu4_ge_576 hinv.cfgOk).1) hinv.agedLe entries view active read _
    (by rw [core.cmp.impls.OrdU64.max_val]; exact Nat.le_max_right _ _) d src tos

/-- Owing more behind a queue whose settled rest is non-empty leaves a
non-empty settled rest. -/
theorem settled_append_ne_nil {α : Type} (p : α → Bool) (l x : List α)
    (h : l.dropWhile p ≠ []) : (l ++ x).dropWhile p ≠ [] := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : p a = true
    · rw [List.cons_append, List.dropWhile_cons_of_pos ha]
      rw [List.dropWhile_cons_of_pos ha] at h
      exact ih h
    · rw [List.cons_append, List.dropWhile_cons_of_neg ha]; simp

end IpLayerFrontFitting

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem host_settle_owed_moves (ran : Host.settle_owed mem h now = ok h') : HostMoves now h h' := by
  walk ran h'
  unfold Host.settle_owed
  answer_steps
  all_goals first
    | exact .same rfl rfl ⟨rfl, rfl⟩
    | (refine .trans ?_ (host_tick_moves (by assumption)).1; exact .same rfl rfl ⟨rfl, rfl⟩)

end IpLayerMoves

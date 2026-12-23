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

namespace IpLayerV6

theorem slice_natBytes16 (P : List UInt8) (a : Nat) (h : a + 16 ≤ P.length) :
    slice P a 16 = natBytes 16 (beNat P a 16) := by
  have hl : (slice P a 16).length = 16 := by simp [slice]; omega
  have hbe : beNat (slice P a 16) 0 16 = beNat P a 16 := by
    unfold beNat
    apply List.foldl_ext
    intro acc k hk
    have hk' := List.mem_range.mp hk
    have hb : byteAt (slice P a 16) k = byteAt P (a + k) := by
      unfold byteAt slice
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [Nat.zero_add, hb]
  rw [← hbe]
  exact (beNat_of_wire_length (slice P a 16) 16 hl).symm

theorem source6_eq (P : List UInt8) (h : 40 ≤ P.length) :
    source6 P = natBytes 16 (v6Src P) :=
  slice_natBytes16 P 8 (by omega)

theorem destination6_eq (P : List UInt8) (h : 40 ≤ P.length) :
    destination6 P = natBytes 16 (v6Dst P) :=
  slice_natBytes16 P 24 (by omega)

end IpLayerV6

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ipInv_with_now
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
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
        case ident4Clock => exact hinv.ident4Clock.advance hge
        case ident4Deadline => exact hinv.ident4Deadline.trans (Nat.add_le_add_right hge _)
        case sent4Ids => exact hinv.sent4Ids.advance hge
        case agedLe => exact Nat.le_trans hinv.agedLe hge)

end IpLayerV4

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A step from `q0` to `q1` followed by a run from `q1` is a run from `q0`. -/
theorem runs_cons {α β : Type} {S : α → β → α → Prop} {q0 q1 q2 : α} {e : β} {es : List β}
    (h1 : S q0 e q1) (h2 : Machines.Rfc.Runs (· = q1) S es q2) :
    Machines.Rfc.Runs (· = q0) S (e :: es) q2 := by
  induction h2 with
  | nil h =>
    subst h
    have h0 : Machines.Rfc.Runs (· = q0) S [] q0 := .nil rfl
    simpa using Machines.Rfc.Runs.snoc h0 h1
  | snoc _ hstep ih => exact .snoc ih hstep

/-- A length of at most 65535 octets fits a `usize`. -/
private theorem le_usize_max (n : Nat) (h : n ≤ 65535) : n ≤ Usize.max := by
  scalar_tac

/-- A configuration to read a fixed header with (`ipv6::fixed` reads no
option, so any one gives the same answer). -/
private def v6Cfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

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
  below : (Whole.whole (.fixed hc) ch).below (.outTooBig t f) = []
  above : (Whole.whole (.fixed hc) ch).above (.outTooBig t f) = []
  up : (Whole.whole (.fixed hc) ch).up (.outTooBig t f) = []
  down : (Whole.whole (.fixed hc) ch).down (.outTooBig t f) = []
  time : (Whole.whole (.fixed hc) ch).time (.outTooBig t f) = some t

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
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q q0 : Whole.State) (pre : List Whole.Ev)
    (ds : List StackBoundary.Frame) (ag : List Whole.Ev) : Prop where
  pre_eq : pre = ds.map (Whole.Ev.outTooBig t) ++ ag
  ag_io : ∀ e ∈ ag,
    (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
    (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
    (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
    (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
    (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) pre q0
  state_eq : q0 = { q with owed := q0.owed, pmtu4 := q0.pmtu4, paths := { q.paths with paths := q0.paths.paths }, aged := q0.aged }
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  host_only : ∃ h1, s1 = { s with host := h1 }
  limit_last : s1.host.limit.last = s.host.limit.last
  none_dropped : pre = [] → s1 = s
  now_eq : pre ≠ [] → s1.host.now.val = t

/-- What an arrival logs ahead of its own event when it settles the owed queue first (`Host.settle_owed`)
and, when it then reads the learned estimates at its time, ages them (`SettleDrops`). -/
def SettlePre
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q q0 : Whole.State) (pre : List Whole.Ev) : Prop :=
  ∃ (ds : List StackBoundary.Frame) (ag : List Whole.Ev), SettleDrops mem c e4 e6 g4 g6 t s s1 q q0 pre ds ag

/-- No event before the arrival's own. -/
theorem settlePre_nil
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    SettlePre mem c e4 e6 g4 g6 t s s q q [] :=
  ⟨[], [],
    { pre_eq := rfl, ag_io := fun _ h => (by cases h), runs := .nil rfl,
      state_eq := owedAged_of_owed rfl, inv := hinv, host_only := ⟨s.host, rfl⟩, limit_last := rfl,
      none_dropped := fun _ => rfl, now_eq := fun h => absurd rfl h }⟩

/-- The drops `ds` from `q` to `q1`, then one silent `age` event `ev` at `t` to `qa`, after which the
host `h1` has its clock at `t`. -/
theorem settlePre_aged
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q1 qa : Whole.State} {ds : List StackBoundary.Frame}
    {h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ev : Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
      (ds.map (Whole.Ev.outTooBig t)) q1)
    (h1eq : q1 = { q with owed := q1.owed })
    (step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 ev qa)
    (io : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t)
    (shape : qa = { q1 with pmtu4 := qa.pmtu4, paths := { q1.paths with paths := qa.paths.paths }, aged := t })
    (inv : IpInv mem c e4 e6 g4 g6 { s with host := h1 } qa)
    (limit : h1.limit.last = s.host.limit.last) (clock : h1.now.val = t) :
    SettlePre mem c e4 e6 g4 g6 t s { s with host := h1 } q qa (ds.map (Whole.Ev.outTooBig t) ++ [ev]) :=
  ⟨ds, [ev],
    { pre_eq := rfl,
      ag_io := fun e he => (by simp only [List.mem_singleton] at he; subst he; exact io),
      runs := Machines.Rfc.Runs.snoc runs step, state_eq := owedAged_of_age h1eq shape, inv := inv,
      host_only := ⟨h1, rfl⟩, limit_last := limit, none_dropped := fun h => absurd h (by simp),
      now_eq := fun _ => clock }⟩

/-- What `Icmp.front_fitting_loop` leaves from `s` and the records `q` at time `t`: the head frames
`drops`, each outgrown, are dropped, each an `outTooBig` event, leaving the records `q'` (only
`owed` changes) and the ring `i'`. -/
structure Settled
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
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

/-- Nothing dropped. -/
private theorem settled_none
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    Settled mem c e4 e6 g4 g6 s q t s.host.icmp q [] :=
  { owedEq := rfl, dropsOutgrown := (fun _ h => by cases h), stateEq := rfl,
    runs := .nil rfl, inv := hinv, count := rfl, len := rfl, same := fun _ => rfl }

/-- Nothing dropped, when the head of the ring (if any) is not outgrown. -/
private theorem fitRest_none (hc : HostConfig) (q : Whole.State)
    (hfit : ∀ f rest, q.owed = f :: rest → outgrown (q.cfg6 hc) q.paths f = false) :
    FitRest hc q q := by
  refine { rest := ?_, fits := fun f rest hf => fits_of_not_outgrown (hfit f rest hf) }
  cases hq : q.owed with
  | nil => rfl
  | cons f rest => rw [List.dropWhile_cons_of_neg (by simp [hfit f rest hq])]

/-- What `Icmp.front_fitting_loop` answers: the head `o` and the ring `i'` left after the
drops `drops`, `Settled`, and `FitRest` when the limits are read exactly (`exact`). -/
structure FrontFittingLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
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
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (active : Slice Pmtu6) (nowArg expiryArg : U64) (exact : Prop) :
    ∀ (fs : List StackBoundary.Frame) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State),
      q.owed = fs → IpInv mem c e4 e6 g4 g6 s q →
      (∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
        path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r ∧
        min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40) →
      (exact → ∀ (d : U128) (src : List UInt8) (tos : Nat) (r : U32),
        path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r →
        r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩))) →
      Nonempty (FrontFittingLoopPost mem c e4 e6 g4 g6 t s q active nowArg expiryArg exact) := by
  intro fs
  induction fs with
  | nil =>
    intro s q hq hinv _ _
    have hlen0 : s.host.icmp.len.val = 0 := by
      have := hinv.owed.frames_len; rw [hq] at this; simpa using this.symm
    have hng : ¬ (s.host.icmp.len > 0#usize) := by scalar_tac
    exact ⟨{
      head := none, ring := s.host.icmp, state := q, drops := []
      run := by rw [icmp.Icmp.front_fitting_loop]; simp only [hng, ↓reduceIte]
      settled := settled_none mem c e4 e6 g4 g6 s q t hinv
      fitted := fun _ => fitRest_none _ q (fun f rest h => by rw [hq] at h; cases h) }⟩
  | cons f rest ih =>
    intro s q hq hinv reads exactly
    have howes : Owes mem s.host.icmp (f :: rest) := hq ▸ hinv.owed
    have hpos : s.host.icmp.len > 0#usize := by
      have := howes.frames_len; simp only [List.length_cons] at this
      show 0 < s.host.icmp.len.val; omega
    have hfmem : f ∈ q.owed := by rw [hq]; exact List.mem_cons_self
    have hflen : f.bytes.length ≤ c.mtu.val := (hinv.owedOk f hfmem).1
    obtain ⟨first, hfirst, hfw⟩ := first_bytes_spec mem s.host.icmp f rest howes
    have hfl : first.length = f.bytes.length := by rw [← hfw, wire_length]
    obtain ⟨ofix, hfix_ok, hfix⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read v6Cfg first)
    have hfw' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) first.val = f.bytes := hfw
    rw [hfw'] at hfix
    obtain ⟨o, hfront, _, _⟩ := front_spec mem s.host.icmp q.owed hinv.owed
    cases ofix with
    | none =>
      have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := by
        rcases hfix with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp; omega
        · simp only [decide_eq_false_iff_not, not_and]; intro _ h6
          exact absurd (show v6Version f.bytes = 6 from h6) h2.2
      refine ⟨{
        head := o, ring := s.host.icmp, state := q, drops := [], run := ?_
        settled := settled_none mem c e4 e6 g4 g6 s q t hinv
        fitted := fun _ => fitRest_none _ q (fun f' rest' h => by
          rw [hq] at h; injection h with h1 _; subst h1; unfold outgrown; rw [his6, Bool.false_and]) }⟩
      rw [icmp.Icmp.front_fitting_loop]
      simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hfront]
    | some f6 =>
      obtain ⟨h40, hv6, _, _, _, _, hdst⟩ := hfix
      have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true := by
        simp only [decide_eq_true_eq]; exact ⟨h40, hv6⟩
      -- The path's limit, read from the entry of the destination's slot.
      obtain ⟨r, hr', hlow⟩ := reads f6.destination (source6 f.bytes) (trafficClass6 f.bytes)
      have hkey : (⟨true, source6 f.bytes, natBytes 16 f6.destination.val, trafficClass6 f.bytes⟩ : PathKey) =
          Whole.key6 f.bytes := by
        show _ = (⟨true, source6 f.bytes, destination6 f.bytes, trafficClass6 f.bytes⟩ : PathKey)
        rw [IpLayerV6.destination6_eq f.bytes h40, ← hdst]
      rw [hkey] at hlow
      have hlow' : min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))) ≤ r.val + 40 := hlow
      have hexact : exact → r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))) := fun hx => by
        have := exactly hx f6.destination (source6 f.bytes) (trafficClass6 f.bytes) r hr'
        rw [hkey] at this; exact this
      have frameWithin : f.bytes.length ≤ 65535 :=
        ((hinv.owedOk f (by rw [hq]; exact List.mem_cons_self)).1).trans hinv.cfgOk.mtu_le
      have hr_le : r.val ≤ s.host.payload_max.2.val := by
        obtain ⟨r', hr'', v⟩ := IpLayerPmtu.path_payload6_spec active s.host.payload_max.2 f6.destination
          nowArg expiryArg
        rw [hr', Result.ok.injEq] at hr''
        rw [hr'', v]; split_ifs <;> omega
      have hlink := hinv.pmax.payload6
      have hcast : (UScalar.cast .Usize r : Usize).val = r.val := U32.cast_Usize_val_eq r
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize r) (y := 40#usize)
        (by
          rw [hcast, show (40#usize : Usize).val = 40 from rfl]
          have bounded : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
          change 65575 ≤ Usize.max at bounded
          omega))
      have hi3_val : i3.val = r.val + 40 := by rw [hi3v, hcast]; rfl
      have hbody : icmp.Icmp.front_fitting_loop mem s.host.icmp active s.host.payload_max.2 nowArg expiryArg =
          (if Slice.len first <= i3 then do
             let o1 ← icmp.Icmp.front mem s.host.icmp
             ok (o1, s.host.icmp.queue, s.host.icmp.bytes, s.host.icmp.count, s.host.icmp.size,
               s.host.icmp.start, s.host.icmp.len)
           else do
             let self1 ← icmp.Icmp.pop mem s.host.icmp
             icmp.Icmp.front_fitting_loop mem self1 active s.host.payload_max.2 nowArg expiryArg) := by
        rw [icmp.Icmp.front_fitting_loop]
        simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hr', lift, hi3, decide_eq_true_eq]
      have hfits_iff : Slice.len first <= i3 ↔ f.bytes.length ≤ r.val + 40 := by
        have hsl : (Slice.len first).val = f.bytes.length := by rw [Slice.len_val]; exact hfl
        constructor
        · intro h; have : (Slice.len first).val ≤ i3.val := h; omega
        · intro h; show (Slice.len first).val ≤ i3.val; omega
      by_cases hfit : Slice.len first <= i3
      · refine ⟨{
          head := o, ring := s.host.icmp, state := q, drops := [], run := ?_
          settled := settled_none mem c e4 e6 g4 g6 s q t hinv
          fitted := fun hx => fitRest_none _ q (fun f' rest' h => by
            rw [hq] at h; injection h with h1 _; subst h1
            unfold outgrown; rw [his6, Bool.true_and, decide_eq_false_iff_not]
            have := hfits_iff.mp hfit; have := hexact hx; omega) }⟩
        rw [hbody]; simp only [hfit, ↓reduceIte, hfront, bind_ok]
      · have hgt : (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))) < f.bytes.length := by
          have := mt hfits_iff.mpr hfit; omega
        have hout : outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true := by
          unfold outgrown; rw [his6, Bool.true_and, decide_eq_true_eq]; exact hgt
        obtain ⟨q_icmp, hpopPost⟩ := pop_spec mem s.host.icmp f rest howes
        have hpop := hpopPost.run; have howes' := hpopPost.owes; have hcnt := hpopPost.count_eq
        let s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s with host := { s.host with icmp := q_icmp } }
        let q1 : Whole.State := { q with owed := rest }
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outTooBig t f) q1 :=
          StepOutTooBigFacts.step (rest := rest)
            { owed_head := hq, is_ipv6 := his6, too_big := hgt, state_eq := rfl }
        have hinv1 : IpInv mem c e4 e6 g4 g6 s1 q1 :=
          IpInvFrame.inv_frame hinv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen] [.owed]
              (by ip_frame_same [hpopPost.count_eq, hpopPost.size_eq])
              (by ip_frame_same)
              (by
                ip_frame_rest
                case owed => exact howes'
                case owedOk => exact fun x hx => hinv.owedOk x (by rw [hq]; exact List.mem_cons_of_mem _ hx))
        obtain ⟨hloopPost⟩ := ih s1 q1 rfl hinv1 reads exactly
        have hloop := hloopPost.run
        have hft := hloopPost.settled
        have hlen1 : q_icmp.len.val + 1 = s.host.icmp.len.val := by
          have h1 := howes'.frames_len
          have h2 := howes.frames_len
          simp only [List.length_cons] at h2; omega
        refine ⟨{
          head := hloopPost.head, ring := hloopPost.ring, state := hloopPost.state
          drops := f :: hloopPost.drops, run := ?_,
          settled :=
            { owedEq := by rw [hq, List.cons_append, ← hft.owedEq]
              dropsOutgrown := by
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hout
                · exact hft.dropsOutgrown x hx
              stateEq := by rw [hft.stateEq]
              runs := runs_cons hstep hft.runs
              inv := hft.inv
              count := hft.count.trans hcnt
              len := by
                have := hft.len
                have h1' : s1.host.icmp.len.val = q_icmp.len.val := rfl
                simp only [List.length_cons]; omega
              same := fun h => nomatch h },
          fitted := fun hx =>
            { rest := by
                rw [(hloopPost.fitted hx).rest, hq, List.dropWhile_cons_of_pos hout]
                rfl
              fits := (hloopPost.fitted hx).fits } }⟩
        rw [hbody]; simp only [hfit, ↓reduceIte, hpop, bind_ok]; exact hloop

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
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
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
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64} {t : Nat} {exact : Prop}
    (P : SettleOwedPost mem c e4 e6 g4 g6 s q now t exact) (pos : 0 < P.ring.len.val) :
    LeftOwed mem s.host now := by
  obtain ⟨entries, active, o, h1, h2, h3⟩ := P.ring_eq
  exact ⟨entries, active, o, P.ring, h1, h2, h3, pos⟩

/-- When the owed queue settles to a message (`LeftOwed`), `Host.settle_owed` leaves it. -/
theorem SettleOwedPost.ring_pos
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64} {t : Nat} {exact : Prop}
    (P : SettleOwedPost mem c e4 e6 g4 g6 s q now t exact) (left : LeftOwed mem s.host now) :
    0 < P.ring.len.val := by
  obtain ⟨entries, active, o, i, h1, h2, h3, h4⟩ := left
  obtain ⟨entries', active', o', g1, g2, g3⟩ := P.ring_eq
  rw [h1, Result.ok.injEq] at g1; subst g1
  rw [h2, Result.ok.injEq] at g2; subst g2
  rw [h3, Result.ok.injEq, Prod.mk.injEq] at g3
  rw [← g3.2]; exact h4

/-- `Host.settle_owed` at `now` from `s` and the records `q`, given the limits it reads are at
least the RFC ones (`reads`), and exactly them when `exact` holds. -/
private theorem settle_owed_core
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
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
    q.owed s q rfl hinv reads exactly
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
  have hbody : Host.settle_owed mem s.host now =
      (if i'.len != s.host.icmp.len then do
         let (_, self1) ← Host.tick mem { s.host with icmp := i' } now
         ok self1
       else ok { s.host with icmp := i' }) := by
    rcases cap : s.host.path_mtu_entries with ⟨count4, count6⟩
    rcases sizes : s.host.payload_max with ⟨v4, v6⟩
    rcases exp : s.host.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    have hexp : expiryArg = exp6 := by simp [expiryArg, exp]
    simp only [sizes, hexp] at hff
    have read' := read
    cases learned : s.host.has_pmtu6 <;>
      simp only [learned, Bool.false_eq_true, ↓reduceIte, cap,
        Slice.index_SliceIndexRangeToUsizeSliceInst] at read' <;>
      simp [Host.settle_owed, cap, sizes, exp, learned, view.read, read', lift,
        show core.cmp.impls.OrdU64.max now s.host.now = nowArg from rfl, hff]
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
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (aged : s.host.has_pmtu6 = true → q.aged = max now.val s.host.now.val) :
    Nonempty (SettleOwedPost mem c e4 e6 g4 g6 s q now t True) := by
  refine settle_owed_core mem c e4 e6 g4 g6 s q now t hinv True ?_
  intro entries view active read
  have aged' : s.host.has_pmtu6 = true → q.aged = (core.cmp.impls.OrdU64.max now s.host.now).val := by
    intro h; rw [core.cmp.impls.OrdU64.max_val]; exact aged h
  refine ⟨fun d src tos => ?_, fun _ d src tos r hr => ?_⟩
  · obtain ⟨r, hr, hrv⟩ := owed_limit_at mem c e4 e6 g4 g6 s q hinv entries view active read _ aged' d src tos
    exact ⟨r, hr, by omega⟩
  · obtain ⟨r', hr', hrv⟩ := owed_limit_at mem c e4 e6 g4 g6 s q hinv entries view active read _ aged' d src tos
    rw [hr, Result.ok.injEq] at hr'; subst hr'; exact hrv

/-- `Host.settle_owed` at `now` from `s` and the records `q` `IpInv` relates, the limits read at
`max now s.host.now`, no earlier than the clock the estimates were aged to: every frame it drops
is outgrown in `q` (`outTooBig` at `t`); the host is left with the ring and its clock ticked to
`max (callNow now) s.host.now` exactly when something was dropped, and the invariant is kept. -/
theorem settle_owed_drops_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    Nonempty (SettleOwedPost mem c e4 e6 g4 g6 s q now t False) := by
  refine settle_owed_core mem c e4 e6 g4 g6 s q now t hinv False ?_
  intro entries view active read
  refine ⟨fun d src tos => ?_, fun h => h.elim⟩
  exact owed_limit_after mem c e4 e6 g4 g6 s q hinv entries view active read _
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

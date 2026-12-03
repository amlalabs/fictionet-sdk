import IpLayerSend
import Ipv6Write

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

theorem ipInv_with_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (now' : U64) (hge : s.host.now.val ≤ now'.val) :
    IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := now' } } q :=
  { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
    pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
    groups4 := hinv.groups4, groups6 := hinv.groups6,
    last4 := hinv.last4, last4Redir := hinv.last4Redir,
    last6 := hinv.last6, reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
    owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
    owedOk := hinv.owedOk, limit := hinv.limit, limit4 := hinv.limit4,
    limitNow := Nat.le_trans hinv.limitNow hge, paths := hinv.paths,
    sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults,
    frozen := hinv.frozen_of rfl rfl rfl rfl rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }

end IpLayerV4

namespace IpLayerFrontFitting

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

/-- The events `prepare` and the arrivals make when they drop outgrown frames
take nothing, give nothing, and happen at `t`. -/
theorem outTooBig_io (hc : HostConfig) (ch : Choices) (t : Nat) (f : StackBoundary.Frame) :
    (Whole.whole hc ch).below (.outTooBig t f) = [] ∧
    (Whole.whole hc ch).above (.outTooBig t f) = [] ∧
    (Whole.whole hc ch).up (.outTooBig t f) = [] ∧
    (Whole.whole hc ch).down (.outTooBig t f) = [] ∧
    (Whole.whole hc ch).time (.outTooBig t f) = some t :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What an arrival logs ahead of its own event when it settles the owed queue first (`Host.settle_owed`):
the `outTooBig` events for the outgrown head messages `ds`, all at `t`, leaving the related state `(s1, q0)`;
with nothing dropped the host is as it was, and the clock moves to `t` when anything was. -/
def SettlePre {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q q0 : Whole.State) (pre : List Whole.Ev) : Prop :=
  ∃ ds : List StackBoundary.Frame, pre = ds.map (Whole.Ev.outTooBig t) ∧
    Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) pre q0 ∧
    q0 = { q with owed := q0.owed } ∧
    IpInv mem c e4 e6 g4 g6 s1 q0 ∧
    (∃ h1, s1 = { s with host := h1 }) ∧ s1.host.limit.last = s.host.limit.last ∧
    (ds = [] → s1 = s) ∧ (ds ≠ [] → s1.host.now.val = t)

/-- What `Icmp.front_fitting_loop` leaves from `s` and the records `q` at time
`t`: the head frames `drops`, exactly the longest outgrown prefix of the owed
queue, are dropped, each an `outTooBig` event, leaving the records `q'` (only
`owed` changes) and the ring `i'`, whose head frame (if any) fits its path. -/
structure Fitted {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (t : Nat)
    (i' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q' : Whole.State)
    (drops : List StackBoundary.Frame) : Prop where
  owedEq : q.owed = drops ++ q'.owed
  rest : q'.owed = q.owed.dropWhile (outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths)
  dropsOutgrown : ∀ f ∈ drops, outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true
  stateEq : q' = { q with owed := q'.owed }
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig t)) q'
  inv : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := i' } } q'
  count : i'.count = s.host.icmp.count
  len : i'.len.val + drops.length = s.host.icmp.len.val
  same : drops = [] → i' = s.host.icmp
  fits : ∀ f rest, q'.owed = f :: rest →
    decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ min (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q'.paths.sendLimit (q'.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))

/-- Nothing dropped, when the head of the ring (if any) is not outgrown;
`Icmp.front` answers about the ring as it is. -/
private theorem fitted_front {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hfit : ∀ f rest, q.owed = f :: rest → outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = false) :
    ∃ o, icmp.Icmp.front mem s.host.icmp = ok o ∧ Fitted mem c e4 e6 g4 g6 s q t s.host.icmp q [] := by
  obtain ⟨o, hfront, _, _⟩ := front_spec mem s.host.icmp q.owed hinv.owed
  refine ⟨o, hfront,
    { owedEq := rfl, rest := ?_, dropsOutgrown := (fun _ h => by cases h), stateEq := rfl,
      runs := .nil rfl, inv := hinv, count := rfl, len := rfl, same := fun _ => rfl,
      fits := fun f rest hf => fits_of_not_outgrown (hfit f rest hf) }⟩
  cases hq : q.owed with
  | nil => rfl
  | cons f rest => rw [List.dropWhile_cons_of_neg (by simp [hfit f rest hq])]

/-- `Icmp.front_fitting_loop` from `s` and the records `q`: the outgrown head
frames are dropped (`outTooBig` at `t`), leaving a head that fits. -/
theorem front_fitting_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat) :
    ∀ (fs : List StackBoundary.Frame) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State),
      q.owed = fs → IpInv mem c e4 e6 g4 g6 s q →
      ∃ (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
        (i' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q' : Whole.State) (drops : List StackBoundary.Frame),
        icmp.Icmp.front_fitting_loop mem s.host.icmp s.host.pmtu6 s.host.payload_max.2 =
          ok (o, i'.queue, i'.bytes, i'.count, i'.size, i'.start, i'.len) ∧
        Fitted mem c e4 e6 g4 g6 s q t i' q' drops := by
  intro fs
  induction fs with
  | nil =>
    intro s q hq hinv
    have hlen0 : s.host.icmp.len.val = 0 := by
      have := hinv.owed.2.2.2.2.2.1; rw [hq] at this; simpa using this.symm
    have hng : ¬ (s.host.icmp.len > 0#usize) := by scalar_tac
    obtain ⟨_, _, hfit⟩ := fitted_front mem c e4 e6 g4 g6 s q t hinv (fun f rest h => by rw [hq] at h; cases h)
    exact ⟨none, s.host.icmp, q, [], by rw [icmp.Icmp.front_fitting_loop]; simp only [hng, ↓reduceIte], hfit⟩
  | cons f rest ih =>
    intro s q hq hinv
    have howes : Owes mem s.host.icmp (f :: rest) := hq ▸ hinv.owed
    have hpos : s.host.icmp.len > 0#usize := by
      have := howes.2.2.2.2.2.1; simp only [List.length_cons] at this
      show 0 < s.host.icmp.len.val; omega
    have hfmem : f ∈ q.owed := by rw [hq]; exact List.mem_cons_self
    have hflen : f.bytes.length ≤ c.mtu.val := (hinv.owedOk f hfmem).1
    obtain ⟨first, hfirst, hfw⟩ := first_bytes_spec mem s.host.icmp f rest howes
    have hfl : first.length = f.bytes.length := by rw [← hfw, wire_length]
    obtain ⟨ofix, hfix_ok, hfix⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read v6Cfg first)
    have hfw' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) first.val = f.bytes := hfw
    rw [hfw'] at hfix
    cases ofix with
    | none =>
      have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := by
        rcases hfix with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp; omega
        · simp only [decide_eq_false_iff_not, not_and]; intro _ h6
          exact absurd (show v6Version f.bytes = 6 from h6) h2.2
      obtain ⟨o, hfront, hfit⟩ := fitted_front mem c e4 e6 g4 g6 s q t hinv
        (fun f' rest' h => by
          rw [hq] at h; injection h with h1 _; subst h1; unfold outgrown; rw [his6, Bool.false_and])
      refine ⟨o, s.host.icmp, q, [], ?_, hfit⟩
      rw [icmp.Icmp.front_fitting_loop]
      simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hfront]
    | some f6 =>
      obtain ⟨h40, hv6, _, _, _, _, hdst⟩ := hfix
      have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true := by
        simp only [decide_eq_true_eq]; exact ⟨h40, hv6⟩
      -- The path's limit, from the entry of the destination's slot.
      obtain ⟨r, hr, hrv⟩ := payload_max6_spec mem c e4 e6 g4 g6 s q hinv f6.destination
        (source6 f.bytes) (trafficClass6 f.bytes)
      have hr' : path_payload6 s.host.pmtu6 s.host.payload_max.2 f6.destination = ok r := by
        unfold Host.payload_max6 at hr; exact hr
      have hkey : (⟨true, source6 f.bytes, natBytes 16 f6.destination.val, trafficClass6 f.bytes⟩ : PathKey) =
          Whole.key6 f.bytes := by
        show _ = (⟨true, source6 f.bytes, destination6 f.bytes, trafficClass6 f.bytes⟩ : PathKey)
        rw [IpLayerV6.destination6_eq f.bytes h40, ← hdst]
      rw [hkey] at hrv
      let cfg := q.cfg6 (hostOf c e4 e6 g4 g6)
      let limit := min cfg.mtu6 (q.paths.sendLimit cfg (Whole.key6 f.bytes))
      have hrmin : r.val + 40 = min 65575 limit := hrv
      have frameWithin : f.bytes.length ≤ 65535 :=
        ((hinv.owedOk f (by rw [hq]; exact List.mem_cons_self)).1).trans hinv.cfgOk.2.1
      have hcast : (UScalar.cast .Usize r : Usize).val = r.val := U32.cast_Usize_val_eq r
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize r) (y := 40#usize)
        (by
          rw [hcast, show (40#usize : Usize).val = 40 from rfl]
          have bounded : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
          change 65575 ≤ Usize.max at bounded
          omega))
      have hi3_val : i3.val = r.val + 40 := by rw [hi3v, hcast]; rfl
      have hbody : icmp.Icmp.front_fitting_loop mem s.host.icmp s.host.pmtu6 s.host.payload_max.2 =
          (if Slice.len first <= i3 then do
             let o1 ← icmp.Icmp.front mem s.host.icmp
             ok (o1, s.host.icmp.queue, s.host.icmp.bytes, s.host.icmp.count, s.host.icmp.size,
               s.host.icmp.start, s.host.icmp.len)
           else do
             let self1 ← icmp.Icmp.pop mem s.host.icmp
             icmp.Icmp.front_fitting_loop mem self1 s.host.pmtu6 s.host.payload_max.2) := by
        rw [icmp.Icmp.front_fitting_loop]
        simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hr', lift, hi3, decide_eq_true_eq]
      have hfits_iff : Slice.len first <= i3 ↔ f.bytes.length ≤ limit := by
        have hsl : (Slice.len first).val = f.bytes.length := by rw [Slice.len_val]; exact hfl
        constructor
        · intro h; have : (Slice.len first).val ≤ i3.val := h; omega
        · intro h; show (Slice.len first).val ≤ i3.val; omega
      by_cases hfit : Slice.len first <= i3
      · obtain ⟨o, hfront, hft⟩ := fitted_front mem c e4 e6 g4 g6 s q t hinv
          (fun f' rest' h => by
            rw [hq] at h; injection h with h1 _; subst h1
            unfold outgrown; rw [his6, Bool.true_and, decide_eq_false_iff_not]
            have := hfits_iff.mp hfit; omega)
        refine ⟨o, s.host.icmp, q, [], ?_, hft⟩
        rw [hbody]; simp only [hfit, ↓reduceIte, hfront, bind_ok]
      · have hgt : limit < f.bytes.length := by
          have := mt hfits_iff.mpr hfit; omega
        have hout : outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true := by
          unfold outgrown; rw [his6, Bool.true_and, decide_eq_true_eq]; exact hgt
        obtain ⟨q_icmp, hpop, howes', hcnt, hsz⟩ := pop_spec mem s.host.icmp f rest howes
        let s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s with host := { s.host with icmp := q_icmp } }
        let q1 : Whole.State := { q with owed := rest }
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outTooBig t f) q1 :=
          ⟨rest, hq, his6, hgt, rfl⟩
        have hinv1 : IpInv mem c e4 e6 g4 g6 s1 q1 :=
          { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
            pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
            groups4 := hinv.groups4, groups6 := hinv.groups6,
            last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
            reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok, owed := howes',
            icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf,
            icmpSize := by rw [hsz]; exact hinv.icmpSize,
            owedOk := fun x hx => hinv.owedOk x (by rw [hq]; exact List.mem_cons_of_mem _ hx),
            limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
            sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone,
            defaults := hinv.defaults, frozen := hinv.frozen_of rfl rfl rfl hcnt rfl, sound := hinv.sound,
            v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
        obtain ⟨o, i', q', drops, hloop, hft⟩ := ih s1 q1 rfl hinv1
        refine ⟨o, i', q', f :: drops, ?_, ?_⟩
        · rw [hbody]; simp only [hfit, ↓reduceIte, hpop, bind_ok]; exact hloop
        · have hlen1 : q_icmp.len.val + 1 = s.host.icmp.len.val := by
            have h1 := howes'.2.2.2.2.2.1
            have h2 := howes.2.2.2.2.2.1
            simp only [List.length_cons] at h2; omega
          exact
            { owedEq := by rw [hq, List.cons_append, ← hft.owedEq]
              rest := by
                rw [hft.rest, hq, List.dropWhile_cons_of_pos hout]
                rfl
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
              same := fun h => nomatch h
              fits := hft.fits }

/-- `Host.settle_owed` at `now` from `s` and the records `q`: `Fitted` for the
drops at `t`, the host left with the ring `i'` and its clock ticked to
`max now s.host.now` exactly when something was dropped, and the invariant
kept. -/
theorem settle_owed_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (now : U64) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ i' n' q' drops,
      Host.settle_owed mem s.host now = ok { s.host with icmp := i', now := n' } ∧
      Fitted mem c e4 e6 g4 g6 s q t i' q' drops ∧
      (drops = [] → n' = s.host.now) ∧
      (drops ≠ [] → n'.val = max now.val s.host.now.val) ∧
      IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := i', now := n' } } q' := by
  obtain ⟨o, i', q', drops, hloop, hft⟩ := front_fitting_loop_spec mem c e4 e6 g4 g6 t q.owed s q rfl hinv
  have hff : icmp.Icmp.front_fitting mem s.host.icmp s.host.pmtu6 s.host.payload_max.2 = ok (o, i') := by
    unfold icmp.Icmp.front_fitting
    rw [hloop, bind_ok]; rfl
  have hbody : Host.settle_owed mem s.host now =
      (if i'.len != s.host.icmp.len then do
         let (_, self1) ← Host.tick mem { s.host with icmp := i' } now
         ok self1
       else ok { s.host with icmp := i' }) := by
    have h1 : Host.settle_owed mem s.host now = (do
        let (_, i1) ← icmp.Icmp.front_fitting mem s.host.icmp s.host.pmtu6 s.host.payload_max.2
        if i1.len != s.host.icmp.len then do
          let (_, self1) ← Host.tick mem { s.host with icmp := i1 } now
          ok self1
        else ok { s.host with icmp := i1 }) := rfl
    rw [h1, hff, bind_ok]
    rfl
  by_cases hd : drops = []
  · have hsame : i'.len = s.host.icmp.len := by rw [hft.same hd]
    refine ⟨i', s.host.now, q', drops, ?_, hft, fun _ => rfl, fun h => absurd hd h, ?_⟩
    · rw [hbody, hsame]; simp
    · exact hft.inv
  · have hne : (i'.len != s.host.icmp.len) = true := by
      have := hft.len
      have hl : drops.length ≠ 0 := fun h => hd (List.eq_nil_of_length_eq_zero h)
      simp only [bne_iff_ne, ne_eq]
      intro he; rw [he] at this; omega
    obtain ⟨eff, h1, htick, heff, hh1⟩ := host_tick_val mem { s.host with icmp := i' } now
    subst hh1
    have heff' : eff.val = max now.val s.host.now.val := by rw [heff]; exact Nat.max_comm _ _
    refine ⟨i', eff, q', drops, ?_, hft, fun h => absurd h hd, fun _ => heff', ?_⟩
    · rw [hbody, hne]
      simp only [↓reduceIte]
      rw [htick, bind_ok]
      rfl
    · have hge : s.host.now.val ≤ eff.val := by rw [heff']; exact Nat.le_max_right _ _
      exact IpLayerV4.ipInv_with_now hft.inv eff hge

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

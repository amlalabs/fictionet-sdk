import IpLayerV6Base

/-! # The first owed ICMP message that fits its path (`Icmp.front_owed`)

`Ip.prepare` answers the first owed ICMP message that fits its path:
`Icmp.front_fitting_loop` drops every head message that is IPv6 and longer than
its path now allows (a Packet Too Big lowered the path's PMTU since the message
was owed, RFC 8201 4: "The node must reduce the size of the packets it is
sending along the path"), each drop being a `Whole.Step.outTooBig`, and answers
the header of the first one that fits.

* `runs_cons`: a step followed by a run is a run;
* `Fitted`: what the drops leave (records, invariant, ring length, the answer);
* `front_fitting_loop_spec`, `front_owed_spec`: `Icmp.front_fitting_loop` and
  `Icmp.front_owed` give `Fitted`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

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

/-- What `Icmp.front_fitting_loop` leaves from `s` and the records `q` at time
`t`: the head frames `drops` are dropped, each an `outTooBig` event, leaving
the records `q'` (only `owed` changes) and the ring `i'`; the answer `o` is the
header of the first frame left, which fits its path. -/
structure Fitted {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (t : Nat)
    (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
    (i' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (q' : Whole.State)
    (drops : List StackBoundary.Frame) : Prop where
  owedEq : q.owed = drops ++ q'.owed
  stateEq : q' = { q with owed := q'.owed }
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig t)) q'
  inv : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := i' } } q'
  count : i'.count = s.host.icmp.count
  len : i'.len.val + drops.length = s.host.icmp.len.val
  noneOfNil : q'.owed = [] → o = none
  nilOfNone : o = none → q'.owed = []
  head : ∀ f rest, q'.owed = f :: rest →
    ∃ hd, o = some hd ∧ hd.len.val = f.bytes.length ∧ hd.len.val ≤ c.mtu.val ∧
      addrOf hd.requested.next_hop = f.nextHop ∧
      hd.requested.bytes.val = f.bytes.length ∧
      hd.requested.tos.val = f.tos ∧ hd.least.val = 0 ∧
      (decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
        f.bytes.length ≤ q'.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 f.bytes))

/-- Nothing dropped: `Icmp.front`'s answer about the ring as it is. -/
private theorem fitted_front {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hfit : ∀ f rest, q.owed = f :: rest →
      decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
        f.bytes.length ≤ q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 f.bytes)) :
    ∃ o, icmp.Icmp.front mem s.host.icmp = ok o ∧ Fitted mem c e4 e6 g4 g6 s q t o s.host.icmp q [] := by
  obtain ⟨o, hfront, hnil, hcons⟩ := front_spec mem s.host.icmp q.owed hinv.owed
  refine ⟨o, hfront,
    { owedEq := rfl, stateEq := rfl, runs := .nil rfl, inv := hinv,
      count := rfl, len := rfl, noneOfNil := hnil, nilOfNone := ?_, head := ?_ }⟩
  · intro ho
    cases hq : q.owed with
    | nil => rfl
    | cons f rest =>
      obtain ⟨hd, hsome, _⟩ := hcons f rest hq
      rw [ho] at hsome; cases hsome
  · intro f rest hf
    obtain ⟨hd, rfl, hl, _, hnh, hby, htos, hleast⟩ := hcons f rest hf
    have hflen : f.bytes.length ≤ c.mtu.val := (hinv.owedOk f (by rw [hf]; exact List.mem_cons_self)).1
    exact ⟨hd, rfl, hl, by omega, hnh, hby, htos, hleast, hfit f rest hf⟩

/-- `Icmp.front_fitting_loop` from `s` and the records `q`: the outgrown head
frames are dropped (`outTooBig` at `t`) and the first one that fits is answered. -/
theorem front_fitting_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat) :
    ∀ (fs : List StackBoundary.Frame) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State),
      q.owed = fs → IpInv mem c e4 e6 g4 g6 s q →
      ∃ (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
        (i' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (q' : Whole.State) (drops : List StackBoundary.Frame),
        icmp.Icmp.front_fitting_loop mem s.host.icmp s.host.pmtu6 s.host.payload_max.2 =
          ok (o, i'.queue, i'.bytes, i'.count, i'.size, i'.start, i'.len) ∧
        Fitted mem c e4 e6 g4 g6 s q t o i' q' drops := by
  intro fs
  induction fs with
  | nil =>
    intro s q hq hinv
    have hlen0 : s.host.icmp.len.val = 0 := by
      have := hinv.owed.2.2.2.2.2.1; rw [hq] at this; simpa using this.symm
    have hng : ¬ (s.host.icmp.len > 0#usize) := by scalar_tac
    obtain ⟨o, _, hfit⟩ := fitted_front mem c e4 e6 g4 g6 s q t hinv (fun f rest h => by rw [hq] at h; cases h)
    refine ⟨none, s.host.icmp, q, [], by rw [icmp.Icmp.front_fitting_loop]; simp only [hng, ↓reduceIte], ?_⟩
    exact
      { hfit with
        noneOfNil := fun _ => rfl, nilOfNone := fun _ => hq,
        head := fun f rest h => by rw [hq] at h; cases h }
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
    obtain ⟨ofix, hfix_ok, hfix⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C first)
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
          rw [hq] at h; injection h with h1 _; subst h1; rw [his6]; intro hc; cases hc)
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
        rw [destination6_eq f.bytes h40, ← hdst]
      rw [hkey] at hrv
      have hlim_le : q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 f.bytes) ≤ c.mtu.val :=
        (sendLimit6_bounds (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) hinv.paths rfl).2
      have hrmin : r.val + 40 = q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 f.bytes) := by
        rw [hrv]; omega
      have hcast : (UScalar.cast .Usize r : Usize).val = r.val := U32.cast_Usize_val_eq r
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize r) (y := 40#usize)
        (by
          rw [hcast, show (40#usize : Usize).val = 40 from rfl]
          have := hinv.icmpSize.2; have := hinv.icmpSize.1
          exact le_usize_max _ (by omega)))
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
      have hfits_iff : Slice.len first <= i3 ↔
          f.bytes.length ≤ q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 f.bytes) := by
        have hsl : (Slice.len first).val = f.bytes.length := by rw [Slice.len_val]; exact hfl
        constructor
        · intro h; have : (Slice.len first).val ≤ i3.val := h; omega
        · intro h; show (Slice.len first).val ≤ i3.val; omega
      by_cases hfit : Slice.len first <= i3
      · obtain ⟨o, hfront, hft⟩ := fitted_front mem c e4 e6 g4 g6 s q t hinv
          (fun f' rest' h _ => by
            rw [hq] at h; injection h with h1 _; subst h1; exact hfits_iff.mp hfit)
        refine ⟨o, s.host.icmp, q, [], ?_, hft⟩
        rw [hbody]; simp only [hfit, ↓reduceIte, hfront, bind_ok]
      · have hgt : q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key6 f.bytes) < f.bytes.length := by
          have := mt hfits_iff.mpr hfit; omega
        obtain ⟨q_icmp, hpop, howes', hcnt, hsz⟩ := pop_spec mem s.host.icmp f rest howes
        let s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb := { s with host := { s.host with icmp := q_icmp } }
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
            sent4Atomic := hinv.sent4Atomic, noIpsec := hinv.noIpsec, heldNone := hinv.heldNone,
            defaults := hinv.defaults, pmtu := hinv.pmtu }
        obtain ⟨o, i', q', drops, hloop, hft⟩ := ih s1 q1 rfl hinv1
        refine ⟨o, i', q', f :: drops, ?_, ?_⟩
        · rw [hbody]; simp only [hfit, ↓reduceIte, hpop, bind_ok]; exact hloop
        · have hlen1 : q_icmp.len.val + 1 = s.host.icmp.len.val := by
            have h1 := howes'.2.2.2.2.2.1
            have h2 := howes.2.2.2.2.2.1
            simp only [List.length_cons] at h2; omega
          exact
            { owedEq := by rw [hq, List.cons_append, ← hft.owedEq]
              stateEq := by rw [hft.stateEq]
              runs := runs_cons hstep hft.runs
              inv := hft.inv
              count := hft.count.trans hcnt
              len := by
                have := hft.len
                have h1' : s1.host.icmp.len.val = q_icmp.len.val := rfl
                simp only [List.length_cons]; omega
              noneOfNil := hft.noneOfNil
              nilOfNone := hft.nilOfNone
              head := hft.head }

/-- `Icmp.front_owed` on `s`'s ring with its Path MTU entries and link
payload: `Fitted` at any time `t`. -/
theorem front_owed_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (t : Nat)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ o i' q' drops,
      icmp.Icmp.front_owed mem s.host.icmp s.host.pmtu6 s.host.payload_max.2 = ok (o, i') ∧
      Fitted mem c e4 e6 g4 g6 s q t o i' q' drops := by
  by_cases h0 : s.host.icmp.len = 0#usize
  · have hq : q.owed = [] := by
      have h1 := hinv.owed.2.2.2.2.2.1
      have : s.host.icmp.len.val = 0 := by rw [h0]; rfl
      exact List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨o, _, hft⟩ := fitted_front mem c e4 e6 g4 g6 s q t hinv (fun f rest h => by rw [hq] at h; cases h)
    refine ⟨none, s.host.icmp, q, [], by unfold icmp.Icmp.front_owed; simp [h0], ?_⟩
    exact
      { hft with
        noneOfNil := fun _ => rfl, nilOfNone := fun _ => hq,
        head := fun f rest h => by rw [hq] at h; cases h }
  · obtain ⟨o, i', q', drops, hloop, hft⟩ := front_fitting_loop_spec mem c e4 e6 g4 g6 t q.owed s q rfl hinv
    refine ⟨o, i', q', drops, ?_, hft⟩
    unfold icmp.Icmp.front_owed icmp.Icmp.front_fitting
    simp only [h0, ↓reduceIte, hloop, bind_ok]
    rfl

end IpLayerFrontFitting

import IpLayer.Lemmas.Send.HeaderSpecV6
import IpLayer.Lemmas.Send.OwedFrame
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.Whole

/-! # IP send, prepare, emit, unsent, pull, want, wake, max_sizes4, and recoverability

This file: `set_acquiring4_spec`, `link_parameters_inv`, `fits_sendLimit`, `pull_spec`, `wake_spec`, `emit_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

/-- `Ip.set_acquiring4` gives `s'`, and the formal host steps to `q'` by the same setting, related again. -/
structure SetAcquiring4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (acquiring : Bool)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q' : Whole.State) : Prop where
  set_eq : Ip.set_acquiring4 mem s acquiring = ok s'
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.setAcquiring4 acquiring) q'
  inv : IpInv mem c e4 e6 g4 g6 s' q'

/-- Changing the acquisition mode advances the formal host by the same setting. -/
theorem set_acquiring4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (acquiring : Bool) :
    ∃ s' q', SetAcquiring4Post mem c e4 e6 g4 g6 s q acquiring s' q' := by
  let s' := { s with host := { s.host with acquiring4 := if acquiring then .OnLink else .No } }
  let q' := { q with acquiring4 := acquiring }
  refine ⟨s', q', { set_eq := ?_, step := rfl, inv := { hinv with pmax := hinv.pmax.frame rfl rfl rfl, acquiring4 := ?_ } }⟩
  · cases acquiring <;> rfl
  · cases acquiring <;> rfl

/-- `Host.link_parameters` gives `host` at the same clock, and the formal host steps to `q'` on the same
notice, related again. -/
structure LinkParametersPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (p : fictionet_interface_packets.LinkParameters)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q' : Whole.State) : Prop where
  run : Host.link_parameters mem s.host p = ok host
  now_eq : host.now = s.host.now
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu (RfcFormIpReading.ipLinkParametersOf p)) q'
  inv : IpInv mem c e4 e6 g4 g6 { s with host := host } q'

/-- An IPv6 link notice changes the effective MTU and native payload limit. -/
theorem link_parameters_inv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (inv : IpInv mem c e4 e6 g4 g6 s q)
    (p : fictionet_interface_packets.LinkParameters) :
    ∃ host q', LinkParametersPost mem c e4 e6 g4 g6 s q p host q' := by
  obtain ⟨lo, hi⟩ := hostOf_mtu4_ge_576 inv.cfgOk
  obtain ⟨host, run, fields⟩ := host_link_parameters_spec mem s.host p
    (by rw [inv.cfgEq]; exact lo) (by rw [inv.cfgEq]; exact hi)
  let seen := RfcFormIpReading.ipLinkParametersOf p
  let q' := { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 seen }
  have step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu seen) q' := rfl
  by_cases valid : 1280 ≤ p.link_mtu.val
  · obtain ⟨mtu, payload, shape⟩ := ite_eq_left valid ▸ fields
    rw [inv.cfgEq] at mtu
    have current : (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = host.link_mtu6.val := by
      simp only [q', Whole.State.cfg6, HostConfig.withLinkMtu6, linkMtuAfter, seen,
        RfcFormIpReading.ipLinkParametersOf, hostOf_mtu6, valid, ↓reduceIte, Option.getD_some, mtu, Nat.min_comm]
    have nonzero : host.link_mtu6 ≠ 0#u32 := by
      intro eq
      rw [eq] at mtu
      have zero : (0#u32 : U32).val = 0 := rfl
      rw [zero] at mtu
      omega
    have limit : host.payload_max.2.val =
        min ((q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535 := by
      rw [current, payload, mtu]
      omega
    have bound : min c.mtu.val 1280 ≤ (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ∧
        (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val := by
      rw [current, mtu]
      omega
    refine ⟨host, q', { run := run, now_eq := by rw [shape], step := step, inv := ?_ }⟩
    rw [shape]
    refine { inv with pmax := { payload4 := inv.pmax.payload4, payload6 := limit, mtu6_eq := ?_,
                                mtu6_floor := bound.1, mtu6_le := bound.2 } }
    change (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 =
      (if host.link_mtu6 = 0#u32 then s.host.config.mtu.val else host.link_mtu6.val)
    rw [ite_eq_right nonzero]
    exact current
  · have same : host = s.host := by simpa only [ite_eq_right valid] using fields
    subst host
    have unchanged : q' = q := by
      simp only [q', linkMtuAfter, seen, RfcFormIpReading.ipLinkParametersOf, ite_eq_right valid]
    exact ⟨s.host, q', { run := run, now_eq := rfl, step := step, inv := unchanged.symm ▸ inv }⟩

/-- Under `PathsInv`, a frame within the least of the link MTU and 1280 octets
fits every path. -/
theorem fits_sendLimit {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) (k : PathKey) {n : Nat} (hn : n ≤ min c.mtu.val 1280) :
    n ≤ st.sendLimit (hostOf c e4 e6 g4 g6) k := by
  cases hk : k.ipv6
  · rw [sendLimit_hostOf, hk]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have := (sendLimit6_bounds (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) hp hk).1; omega

/-! ## `pull`, `want`, `wake`, `prepare`, `emit`, `unsent`, `max_sizes4` -/

theorem pull_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull
      mem s now = ok (.Nothing, s) := rfl

/-- `Ip.wake` answers `w`: 0 while frames are owed or a send waits, else the earlier of the send's and the
reassemblies' wake-ups, `u64::MAX` only when neither wants one. -/
structure WakePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (w : U64) : Prop where
  wake_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w
  owed_zero : q.owed ≠ [] → w.val = 0
  want_zero : s.host.want_wake = 0#u64 → w.val = 0
  min_eq : q.owed = [] → w.val = min s.host.want_wake.val s.reasm.earliest.val
  /-- With nothing owed and no send waiting, the reassemblies' wake-up, `u64::MAX` exactly when there are
  none. -/
  earliest_eq : q.owed = [] → s.host.want_wake = core.num.U64.MAX →
    w = s.reasm.earliest ∧ (q.reasm = [] ↔ w.val = U64.max)
  max_idle : q.owed = [] → w.val = U64.max →
    q.reasm = [] ∧ s.host.want_wake = core.num.U64.MAX

theorem wake_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ w : U64, WakePost mem s q w := by
  have hlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
  obtain ⟨hrw, hiff, _⟩ := reasm_wake_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm hinv.reasm
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  by_cases hgt : s.host.icmp.len > 0#usize
  · have hne : q.owed ≠ [] := by
      intro hnil; rw [hnil] at hlen; simp only [List.length_nil] at hlen; scalar_tac
    refine ⟨0#u64,
      { wake_eq := by unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake; simp [hgt], owed_zero := fun _ => rfl, want_zero := fun _ => rfl,
        min_eq := fun hnil => absurd hnil hne, earliest_eq := fun hnil _ => absurd hnil hne,
        max_idle := fun hnil _ => absurd hnil hne }⟩
  · have hz : s.host.icmp.len.val = 0 := by scalar_tac
    have hnil : q.owed = [] := List.eq_nil_of_length_eq_zero (by omega)
    let w : U64 := if s.host.want_wake < s.reasm.earliest then s.host.want_wake else s.reasm.earliest
    have hw_ok : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w := by
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      simp only [hgt, ↓reduceIte, hrw, bind_ok]
      dsimp only [w]; split_ifs <;> rfl
    have hw_min : w.val = min s.host.want_wake.val s.reasm.earliest.val := by
      dsimp only [w]; split_ifs <;> scalar_tac
    refine ⟨w,
      { wake_eq := by simpa [Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake] using hw_ok,
        owed_zero := fun h => absurd hnil h, want_zero := ?_, min_eq := fun _ => hw_min,
        earliest_eq := ?_, max_idle := ?_ }⟩
    · intro h0; rw [hw_min, h0]; simp
    · intro _ hmax
      have hnot : ¬ (s.host.want_wake < s.reasm.earliest) := by
        have h1 : s.host.want_wake.val = U64.max := by rw [hmax, hmax64]
        have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
        scalar_tac
      have hwe : w = s.reasm.earliest := by dsimp only [w]; simp [hnot]
      exact ⟨hwe, by rw [hwe]; exact hiff⟩
    · intro _ hwmax
      rw [hw_min] at hwmax
      have h1 : s.host.want_wake.val ≤ U64.max := by scalar_tac
      have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
      have hww_max : s.host.want_wake.val = U64.max := by omega
      have hea_max : s.reasm.earliest.val = U64.max := by omega
      exact ⟨hiff.mpr hea_max, UScalar.eq_of_val_eq (by rw [hww_max, hmax64])⟩

/-- `Ip.emit` writes the first owed frame `f` into `out'` and gives `s'`; the formal host sends it,
stepping to `q'` with `rest` owed, related again. -/
structure EmitPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64) (t : Nat)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (out' : Slice U8) (q' : Whole.State) : Prop where
  emit_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s now out = ok (s', out')
  length_eq : out'.length = f.bytes.length
  wire_eq : wire out'.val = f.bytes
  now_val : s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  count_eq : s'.host.icmp.count = s.host.icmp.count
  reasm_eq : s'.reasm = s.reasm
  q_reasm_eq : q'.reasm = q.reasm
  owed_eq : q'.owed = rest
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.out t f) q'
  inv : IpInv mem c e4 e6 g4 g6 s' q'

theorem emit_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64) (t : Nat)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (howed : q.owed = f :: rest)
    (hlen : out.length = f.bytes.length)
    (hfit : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))) :
    ∃ s' out' q', EmitPost mem c e4 e6 g4 g6 s q now t f rest out s' out' q' := by
  have howed_mem : f ∈ q.owed := by rw [howed]; exact List.mem_cons_self
  obtain ⟨hflen, hftos, hfv4, hfhop⟩ := hinv.owedOk f howed_mem
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have htick : Host.tick mem s.host now = ok (eff, { s.host with now := eff }) :=
    host_tick_spec mem s.host now
  have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val :=
    ipEff_val now s.host.now
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  obtain ⟨q_icmp, out', hpopPost⟩ :=
    pop_into_spec mem s.host.icmp f rest out (howed ▸ hinv.owed) hlen
  have hpop := hpopPost.run; have hout_len := hpopPost.out_length
  have hout_wire := hpopPost.out_wire; have howes' := hpopPost.owes; have hcnt := hpopPost.count_eq
  have hsz := hpopPost.size_eq
  obtain ⟨hfh, paths', hcache, hpaths'⟩ := hfhop q.paths hinv.paths
  let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb :=
    { s with host := { s.host with now := eff, icmp := q_icmp } }
  have hemit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s now out =
      ok (s', out') := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
    rw [htick, bind_ok]
    change (icmp.Icmp.pop_into mem s.host.icmp out >>= fun (i, out1) =>
      ok ({ s with host := { s.host with now := eff, icmp := i } }, out1)) = ok (s', out')
    rw [hpop, bind_tc_ok]
  by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
  · let q' : Whole.State :=
      { q with owed := rest, paths := paths',
               sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.out t f) q' := by
      refine Whole.StepOutFacts.step (rest := rest) (paths := paths')
        { owed_head := howed, fits_link := ?_, fits_path := ?_, first_hop := hfh, cache := hcache,
          next_state := ?_ }
      · simpa only [his6, ↓reduceIte] using Nat.le_trans (hfit his6) (Nat.min_le_left _ _)
      · simpa only [his6, ↓reduceIte] using Nat.le_trans (hfit his6) (Nat.min_le_right _ _)
      · simp [his6, q']
    have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax.frame rfl rfl rfl, addr4 := hinv.addr4, addr6 := hinv.addr6,
        groups4 := hinv.groups4, groups6 := hinv.groups6,
        last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
        reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok, owed := howes',
        icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf,
        icmpSize := by rw [hsz]; exact hinv.icmpSize,
        owedOk := fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx),
        limit := hinv.limit, limit4 := hinv.limit4, limitNow := ⟨Nat.le_trans hinv.limitNow.1 heff_ge, by show eff.val < U64.max; have := hinv.limitNow.2; omega⟩,
        paths := hpaths', sent4Atomic := hinv.sent4Atomic,
        heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults,
        frozen := hinv.frozen_of rfl rfl rfl hcnt rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := ⟨hcache.2.2.1.trans hinv.pmtu.1, hinv.pmtu.2⟩, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
    exact ⟨s', out', q',
      { emit_eq := hemit, length_eq := hout_len, wire_eq := hout_wire, now_val := heff_val, count_eq := hcnt,
        reasm_eq := rfl, q_reasm_eq := rfl, owed_eq := rfl, step := hstep, inv := hinv' }⟩
  · have his6_f : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
      Bool.eq_false_iff.mpr his6
    have hflen4 : f.bytes.length ≤ c.mtu.val := hflen
    obtain ⟨dg, hdgOwed⟩ := owed_ipv4 (hfv4 his6_f).1
    have hdg := hdgOwed.meaning; have hfo := hdgOwed.offset_zero
    have hdg_at : Ipv4Atomic dg := ⟨hdgOwed.df, hdgOwed.mf, hfo⟩
    have huniq' : Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl (q.sent4 ++ [(t, dg)]) :=
      id_unique_append_atomic _ t (hostOf_mdl_pos c e4 e6 g4 g6) q.sent4 dg hinv.sent4Atomic hdg_at
    let q' : Whole.State :=
      { q with owed := rest, paths := paths', sent4 := q.sent4 ++ [(t, dg)] }
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.out t f) q' := by
      refine Whole.StepOutFacts.step (rest := rest) (paths := paths')
        { owed_head := howed, fits_link := ?_, fits_path := ?_, first_hop := hfh, cache := hcache,
          next_state := ?_ }
      · simp [his6_f, hostOf, RfcFormIpReading.ipHostOf, hflen4]
      · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
        rw [sendLimit_cfg6_v4]; exact hflen4
      · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨dg, hdg, by simpa [hfo] using huniq', by simp [q', hfo]⟩
    have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax.frame rfl rfl rfl, addr4 := hinv.addr4, addr6 := hinv.addr6,
        groups4 := hinv.groups4, groups6 := hinv.groups6,
        last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
        reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok, owed := howes',
        icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf,
        icmpSize := by rw [hsz]; exact hinv.icmpSize,
        owedOk := fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx),
        limit := hinv.limit, limit4 := hinv.limit4, limitNow := ⟨Nat.le_trans hinv.limitNow.1 heff_ge, by show eff.val < U64.max; have := hinv.limitNow.2; omega⟩,
        paths := hpaths',
        sent4Atomic := fun p hp => by
          simp only [q', List.mem_append, List.mem_singleton] at hp
          rcases hp with hm | rfl
          · exact hinv.sent4Atomic p hm
          · exact hdg_at,
        heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults,
        frozen := hinv.frozen_of rfl rfl rfl hcnt rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := ⟨hcache.2.2.1.trans hinv.pmtu.1, hinv.pmtu.2⟩, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
    exact ⟨s', out', q',
      { emit_eq := hemit, length_eq := hout_len, wire_eq := hout_wire, now_val := heff_val, count_eq := hcnt,
        reasm_eq := rfl, q_reasm_eq := rfl, owed_eq := rfl, step := hstep, inv := hinv' }⟩

/-- `Ip.unsent` drops the first owed frame `f` and gives `s'` at the same clock; the formal host steps to
`q'` with `rest` owed, related again. -/
structure UnsentPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q' : Whole.State) : Prop where
  unsent_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why = ok s'
  now_eq : s'.host.now = s.host.now
  count_eq : s'.host.icmp.count = s.host.icmp.count
  reasm_eq : s'.reasm = s.reasm
  q_reasm_eq : q'.reasm = q.reasm
  owed_eq : q'.owed = rest
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outUnsent f (sendRefusalOf why)) q'
  inv : IpInv mem c e4 e6 g4 g6 s' q'

theorem unsent_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (howed : q.owed = f :: rest) :
    ∃ s' q', UnsentPost mem c e4 e6 g4 g6 s q now why f rest s' q' := by
  obtain ⟨q_icmp, hpopPost⟩ := pop_spec mem s.host.icmp f rest (howed ▸ hinv.owed)
  have hpop := hpopPost.run; have howes' := hpopPost.owes; have hcnt := hpopPost.count_eq
  have hsz := hpopPost.size_eq
  let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb := { s with host := { s.host with icmp := q_icmp } }
  let q' : Whole.State := { q with owed := rest }
  have hunsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why =
      ok s' := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    rw [hpop]; simp [s']
  have howed_mem : f ∈ q.owed := by rw [howed]; exact List.mem_cons_self
  have hfh := ((hinv.owedOk f howed_mem).2.2.2 q.paths hinv.paths).1
  have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outUnsent f (sendRefusalOf why)) q' :=
    ⟨rest, howed, hfh, rfl⟩
  have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
    { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
      pmax := hinv.pmax.frame rfl rfl rfl, addr4 := hinv.addr4, addr6 := hinv.addr6,
      groups4 := hinv.groups4, groups6 := hinv.groups6,
      last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
      reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok, owed := howes',
      icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf,
      icmpSize := by rw [hsz]; exact hinv.icmpSize,
      owedOk := fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx),
      limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
      sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults, frozen := hinv.frozen_of rfl rfl rfl hcnt rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
  exact ⟨s', q',
    { unsent_eq := hunsent, now_eq := rfl, count_eq := hcnt, reasm_eq := rfl, q_reasm_eq := rfl,
      owed_eq := rfl, step := hstep, inv := hinv' }⟩

/-- RFC 1122 3.4 `GET_MAXSIZES` API call (`Ip.max_sizes4`) refines `Whole.Step.maxSizes`. -/
theorem max_sizes4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (now : U64) (query : U32 × U32 × U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
          ans.1.val ans.2.val) q := by
  obtain ⟨hlo, hhi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  have hrecv : (hostOf c e4 e6 g4 g6).emtu4 = s.host.config.mtu.val := by
    rw [hcfg]
    simp only [hostOf, RfcFormIpReading.ipHostOf, ipv4MinReassembly]
    omega
  have hsend : q.paths.sendLimit (hostOf c e4 e6 g4 g6)
      ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
        s.host.config.mtu.val := by
    rw [sendLimit_hostOf, hcfg]
    rfl
  obtain ⟨ans, hans, hspec⟩ := IpLayerPmtu.max_sizes4_observed mem s now query (hostOf c e4 e6 g4 g6) q.paths
    (by rw [hcfg]; exact hlo) (by rw [hcfg]; exact hhi)
    (by rw [hcfg]; exact hinv.pmax.payload4) hrecv hsend
    (hinv.pmtu4.2 _ (by unfold IpLayerPmtu.pathSlot4; exact List.getElem_mem _))
  refine ⟨ans, hans, ?_, rfl⟩
  rw [hinv.pmtu4.1]
  exact hspec

/-- **Conversely**, a related log that can still be finished from `t` kept its deadlines, and no slot of
the table is past its deadline at `t`. -/
theorem not_overdue_of_recoverable
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (q : Whole.State)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Nat)
    (hrec : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Recoverable l t) :
    LogOnTime c e4 e6 g4 g6 l ∧ ¬ q.Overdue (hostOf c e4 e6 g4 g6) t :=
  not_overdue_of_recoverable_sound c e4 e6 g4 g6 l q hrun (fun k r hm _ => hinv.sound k r hm) t hrec

/-- The `OnTime` obligation of a call whose events `es` are at `c` or untimed, from the related state
`(l, q0)` to the related state `(l ++ es, q)`. -/
theorem onTime_of_runs
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s0 s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l es : List Whole.Ev) (q0 q : Whole.State)
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q0)
    (hinv0 : IpInv mem c e4 e6 g4 g6 s0 q0)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ es) q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Nat)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es t t :=
  onTime_of_runs_sound mem c e4 e6 g4 g6 s l es q0 q hrun0 (fun k r hm _ => hinv0.sound k r hm) hrun
    hinv.toIpInv0 t hat

/-- The reassemblies of a held state that are not finished are those of the state without the held one. -/
theorem held_sound {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {l : List Whole.Ev} {q : Whole.State} {k : FictionetSpec.Ip.Host.Key}
    {r : FictionetSpec.Ip.Host.Reassembly} {n : Nat} {z : FictionetSpec.Ip.Host.Zero}
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hmem : (k, r) ∈ q.reasm) (hfin : Finished r n z)
    (hsound : ∀ k' r', (k', r') ∈ q.reasm.filter (fun e => decide (e.1 ≠ k)) → IpLayerRuns.Sound r') :
    ∀ k' r', (k', r') ∈ q.reasm → (¬ ∃ n z, Finished r' n z) → IpLayerRuns.Sound r' := by
  intro k' r' hm hun
  by_cases hk : k' = k
  · subst hk
    have := IpLayerReassemble.pairwise_unique_val (IpLayerRuns.specInv_of_runs hrun).1 hm hmem
    subst this
    exact absurd ⟨n, z, hfin⟩ hun
  · exact hsound k' r' (List.mem_filter.mpr ⟨hm, by simp [hk]⟩)

theorem finished_of_nil
    (_mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (_s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (q : Whole.State)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hlog : LogOnTime c e4 e6 g4 g6 l)
    (hnil : q.owed = []) (hreasm : q.reasm = []) (hheld : q.held = none) :
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Finished l :=
  Whole.WholeFinished.finished
    { runs := hrun, owed_nil := hnil, reasm_nil := hreasm, held_none := hheld, on_time := hlog }

/-- A payload over the link limit is over any learned IPv4 path limit. -/
theorem header_ipv4_oversize
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (sa da : Std.Array U8 4#usize)
    (hsrc : rq.source = .V4 sa) (hdst : rq.destination = .V4 da)
    (probe : U32) (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s { rq with payload := probe } = ok (.Now hd))
    (oversize : rq.payload > s.host.payload_max.1) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s rq = ok (.Never .TooLarge) := by
  obtain ⟨most4, cap, value⟩ :=
    IpLayerPmtu.payload_max4_native mem s.host (core.num.U32.from_be_bytes da)
  have belowLink : most4.val ≤ s.host.payload_max.1.val := by
    rw [value]
    split
    · exact min_le_left _ _
    · exact Nat.le_refl _
  exact header_ipv4_path_oversize mem s rq sa da hsrc hdst probe hd route most4 cap
    (Nat.lt_of_le_of_lt belowLink oversize)

/-- A routed IPv4 send uses the ceiling exposed to the transport. Accepted
packets are atomic and an oversized request returns its size error. -/
theorem ipv4_send_current_path_rfc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (now : U64)
    (src dst : Std.Array U8 4#usize) (sizes : U32 × U32)
    (source : rq.source = .V4 src) (destination : rq.destination = .V4 dst)
    (minLink : 576 ≤ s.host.config.mtu.val) (maxLink : s.host.config.mtu.val ≤ 65535)
    (linkPayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20)
    (query : Ip.max_sizes4 mem s now
      (core.num.U32.from_be_bytes src, core.num.U32.from_be_bytes dst, rq.tos) = ok sizes)
    (probe : U32) (hprobe : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s { rq with payload := probe } = ok (.Now hprobe)) :
    (rq.payload.val > sizes.2.val →
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq =
        ok (.Never .TooLarge)) ∧
    (∀ hd, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
        mem s rq = ok (.Now hd) →
      ∀ (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (out sent : Slice U8),
        out.length = 20 + rq.payload.val →
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
          mem s now rq out = ok (s', sent) →
        ∃ d, Ipv4Encodes d (List.map (fun b : U8 => UInt8.ofBitVec b.bv) sent.val) ∧
          Ipv4Atomic d ∧ d.header.identification.toNat = 0 ∧
          d.header.totalLength.toNat ≤ sizes.2.val + 20 ∧
          ∀ frags, ¬ Ipv4Fragmentation (sizes.2.val + 20) d frags) := by
  let addr := core.num.U32.from_be_bytes dst
  obtain ⟨cap, capRun, capValue⟩ := IpLayerPmtu.payload_max4_native mem s.host addr
  obtain ⟨measured, read, _, value⟩ := IpLayerPmtu.max_sizes4_native mem s now
    (core.num.U32.from_be_bytes src, addr, rq.tos) minLink maxLink linkPayload
  rw [query, Result.ok.injEq] at read
  subst measured
  have same : cap = sizes.2 := UScalar.eq_of_val_eq (by rw [capValue, linkPayload, value])
  have rejects := header_ipv4_path_oversize mem s rq src dst source destination probe hprobe
    route cap capRun
  have refuses (large : rq.payload.val > sizes.2.val) :
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq =
        ok (.Never .TooLarge) := by
    apply rejects
    rw [same]
    exact large
  refine ⟨refuses, ?_⟩
  intro hd accepted s' out sent outLength wrapped
  have payloadFits : rq.payload.val ≤ sizes.2.val := by
    by_contra large
    have rejected := refuses (Nat.lt_of_not_ge large)
    simp only [accepted, Result.ok.injEq] at rejected
    cases rejected
  have capFitsLink : sizes.2.val ≤ s.host.config.mtu.val - 20 := by
    rw [value]
    split
    · exact min_le_left _ _
    · exact Nat.le_refl _
  obtain ⟨d, hwa⟩ := wrap_ipv4_atomic mem s s' rq now src dst out sent
    source destination (by omega) (by omega) (sizes.2.val + 20) (by omega) wrapped
  refine ⟨d, hwa.encodes, hwa.atomic, hwa.ident_zero, hwa.total_le, fun _ fragmented => ?_⟩
  exact Bool.noConfusion (hwa.atomic.1.symm.trans fragmented.1)

/-- `Ip.want` gives `s'`, changing neither the clock, the owed queue's ring nor the reassemblies, related to
the same formal host. -/
structure WantPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  want_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s'
  now_eq : s'.host.now = s.host.now
  count_eq : s'.host.icmp.count = s.host.icmp.count
  reasm_eq : s'.reasm = s.reasm
  inv : IpInv mem c e4 e6 g4 g6 s' q

/-- `Ip.want` always succeeds and preserves `IpInv` (only possibly setting `want_wake := 0`). -/
theorem want_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ s', WantPost mem c e4 e6 g4 g6 s q now rq s' := by
  obtain ⟨o, hho⟩ := header_spec mem c e4 e6 g4 g6 s q rq hinv
  have hhf : Host.header_for mem s.host rq = ok o := hho.header_eq
  cases o with
  | Now _ => exact ⟨s, { want_eq := by unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want; rw [call_time_eq, bind_ok, hhf, bind_ok]; simp, now_eq := rfl, count_eq := rfl, reasm_eq := rfl, inv := hinv }⟩
  | Never _ => exact ⟨s, { want_eq := by unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want; rw [call_time_eq, bind_ok, hhf, bind_ok]; simp, now_eq := rfl, count_eq := rfl, reasm_eq := rfl, inv := hinv }⟩
  | Later =>
    have hinv_ww : ∀ (ww : U64), IpInv mem c e4 e6 g4 g6 { s with host := { s.host with want_wake := ww } } q := fun ww =>
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk, pmax := hinv.pmax.frame rfl rfl rfl,
        addr4 := hinv.addr4, addr6 := hinv.addr6, groups4 := hinv.groups4, groups6 := hinv.groups6,
        last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
        reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok, owed := hinv.owed,
        icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize, owedOk := hinv.owedOk,
        limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
        sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults,
        frozen := hinv.frozen_of rfl rfl rfl rfl rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
    let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
    have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    obtain ⟨i, hi, hiv⟩ := ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := 1000#u64) (by decide))
    by_cases hlt : eff < i
    · have hmax64 : core.num.U64.MAX.val = U64.max := by
        simp only [core.num.U64.MAX, U64.max, U64.numBits]; rfl
      have hi_val : i.val = U64.max - 1000 := by
        have h1000 : (1000#u64 : U64).val = 1000 := rfl
        rw [hiv.1, hmax64, h1000]
      obtain ⟨i1, hi1, _⟩ := ok_of_spec
        (U64.add_spec (x := eff) (y := 1000#u64) (by
          have hltv : eff.val < i.val := hlt
          have h1000 : (1000#u64 : U64).val = 1000 := rfl
          have hmax_ge : 1000 ≤ U64.max := by simp [U64.max, U64.numBits]
          omega))
      exact ⟨{ s with host := { s.host with want_wake := i1 } },
        { want_eq := by
            unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want; rw [call_time_eq, bind_ok, hhf, bind_ok]
            simp only [bind_ok, ↓reduceIte]; rw [heff_ok, bind_ok, hi, bind_ok]; simp only [hlt, ↓reduceIte]
            rw [hi1, bind_ok]
          now_eq := rfl, count_eq := rfl, reasm_eq := rfl, inv := hinv_ww i1 }⟩
    · exact ⟨{ s with host := { s.host with want_wake := 0#u64 } },
        { want_eq := by
            unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want; rw [call_time_eq, bind_ok, hhf, bind_ok]
            simp only [bind_ok, ↓reduceIte]; rw [heff_ok, bind_ok, hi, bind_ok]; simp only [hlt, ↓reduceIte]
          now_eq := rfl, count_eq := rfl, reasm_eq := rfl, inv := hinv_ww 0#u64 }⟩

end IpLayerSend

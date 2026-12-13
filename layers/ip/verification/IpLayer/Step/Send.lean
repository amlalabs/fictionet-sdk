import IpLayer.Lemmas.Send.HeaderSpecV6
import IpLayer.Lemmas.Send.OwedFrame
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.Whole
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Effect.Ip.Wake
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IP send, prepare, emit, unsent, pull, want, wake, max_sizes4, and recoverability

This file: `set_acquiring4_spec`, `link_parameters_inv`, `fits_sendLimit`, `pull_spec`, `wake_spec`, `emit_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip.set_acquiring4` gives `s'`, and the formal host steps to `q'` by the same setting, related again. -/
structure SetAcquiring4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (acquiring : Bool)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  set_eq : Ip.set_acquiring4 mem s acquiring = ok s'
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.setAcquiring4 acquiring) q'
  inv : IpInv mem c e4 e6 g4 g6 s' q'

/-- Changing the acquisition mode advances the formal host by the same setting. -/
theorem set_acquiring4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (acquiring : Bool) :
    ∃ s' q', SetAcquiring4Post mem c e4 e6 g4 g6 s q acquiring s' q' := by
  let s' := { s with host := { s.host with acquiring4 := if acquiring then .OnLink else .No } }
  let q' := { q with acquiring4 := acquiring }
  refine ⟨s', q', { set_eq := ?_, step := rfl, inv := ?_ }⟩
  · cases acquiring <;> rfl
  · refine IpInvFrame.inv_frame hinv [.acquiring4] [.acquiring4] (by ip_frame_same) (by ip_frame_same) ?_
    ip_frame_rest
    case acquiring4 => cases acquiring <;> rfl

/-- `Host.link_parameters` gives `host` at the same clock, and the formal host steps to `q'` on the same
notice, related again. -/
structure LinkParametersPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (p : fictionet_interface_packets.LinkParameters)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  run : Host.link_parameters mem s.host p = ok host
  now_eq : host.now = s.host.now
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu (RfcFormIpReading.ipLinkParametersOf p)) q'
  inv : IpInv mem c e4 e6 g4 g6 { s with host := host } q'

/-- An IPv6 link notice changes the effective MTU and native payload limit. -/
theorem link_parameters_inv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (inv : IpInv mem c e4 e6 g4 g6 s q)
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
    refine IpInvFrame.inv_frame inv [.payloadMax, .linkMtu6] [.linkMtu6] (by ip_frame_same) (by ip_frame_same) ?_
    ip_frame_rest
    case pmax =>
      refine { payload4 := inv.pmax.payload4, payload6 := limit, mtu6_eq := ?_,
               mtu6_floor := bound.1, mtu6_le := bound.2 }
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
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull
      mem s now = ok (.Nothing, s) := rfl

/-- `Ip.wake` answers `w`: 0 while frames are owed and none is deferred at a clock IP's time has
not passed, the earliest of the time after the deferral and the wake-ups while one is, else the earlier
of the send's and the reassemblies' wake-ups, `u64::MAX` only when neither wants one. -/
structure WakePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (w : U64) : Prop where
  wake_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w
  effect : IpEffect.IpWakeRun s w
  owed_zero : q.owed ≠ [] → s.retry = none → ¬ IpEffect.DeferredLive s → w.val = 0
  /-- Owed and deferred with no retry: never after the time after the deferral, and not
  never. -/
  owed_deferred : q.owed ≠ [] → s.retry = none → IpEffect.DeferredLive s →
    w.val ≤ IpEffect.deferredNext s ∧ w.val < U64.max
  want_zero : s.host.want_wake = 0#u64 → w.val = 0
  /-- Never after the reassemblies' wake-up. -/
  le_earliest : w.val ≤ s.reasm.earliest.val
  min_eq : q.owed = [] →
    w.val = min (IpEffect.identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val)
  /-- With nothing owed and no send waiting, the reassemblies' wake-up, `u64::MAX` exactly when there are
  none. -/
  earliest_eq : q.owed = [] → s.host.want_wake = core.num.U64.MAX →
    s.host.ident4_wake = 0#u64 →
    w = s.reasm.earliest ∧ (q.reasm = [] ↔ w.val = U64.max)
  max_idle : q.owed = [] → w.val = U64.max →
    q.reasm = [] ∧ s.host.want_wake = core.num.U64.MAX

theorem wake_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ w : U64, WakePost mem s q w := by
  have hlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
  obtain ⟨_, hiff, _⟩ := reasm_wake_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm hinv.reasm
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨w, hw_ok, hrun⟩ := IpEffect.ip_wake_effect mem s
    (let ⟨o, read, _⟩ := front_spec mem s.host.icmp q.owed hinv.owed; ⟨o, read⟩)
  have hnil_iff : q.owed = [] ↔ s.host.icmp.len.val = 0 := by
    rw [← hlen]; exact List.length_eq_zero_iff.symm
  have hmin : q.owed = [] →
      w.val = min (IpEffect.identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) :=
    fun h => hrun.quiet (hnil_iff.mp h)
  refine ⟨w,
    { wake_eq := hw_ok, effect := hrun,
      owed_zero := fun h none hl => hrun.owed (fun hz => h (hnil_iff.mpr hz)) none hl,
      owed_deferred := fun h none hl => hrun.deferred_le (fun hz => h (hnil_iff.mpr hz)) none hl,
      want_zero := ?_, le_earliest := hrun.le_earliest, min_eq := hmin,
      earliest_eq := ?_, max_idle := ?_ }⟩
  · intro h0
    have hw0 : s.host.want_wake.val = 0 := by rw [h0]; rfl
    have := hrun.bounded
    rw [hw0] at this
    omega
  · intro hnil hmax hidmax
    have hw := hmin hnil
    have h1 : s.host.want_wake.val = U64.max := by rw [hmax, hmax64]
    have hid : IpEffect.identificationWake s.host.ident4_wake = U64.max := by
      rw [hidmax]; rfl
    have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
    have hwe : w = s.reasm.earliest := UScalar.eq_of_val_eq (by rw [hw, h1, hid]; omega)
    exact ⟨hwe, by rw [hwe]; exact hiff⟩
  · intro hnil hwmax
    have hw := hmin hnil
    rw [hw] at hwmax
    have h1 : s.host.want_wake.val ≤ U64.max := by scalar_tac
    have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
    have hww_max : s.host.want_wake.val = U64.max := by omega
    have hea_max : s.reasm.earliest.val = U64.max := by omega
    exact ⟨hiff.mpr hea_max, UScalar.eq_of_val_eq (by rw [hww_max, hmax64])⟩

/-- `Ip.emit` writes the first owed frame `f` into `out'` and gives `s'`; the formal host sends it,
stepping to `q'` with `rest` owed, related again. -/
structure EmitPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (out' : Slice U8) (q' : Whole.State) : Prop where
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
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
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
  let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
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
      IpInvFrame.inv_frame hinv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .now] [.paths, .owed, .sent6]
          (by ip_frame_same [hpopPost.count_eq, hpopPost.size_eq])
          (by ip_frame_same)
          (by
            ip_frame_rest
            case owed => exact howes'
            case owedOk => exact fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx)
            case limitLeNow => exact Nat.le_trans hinv.limitLeNow heff_ge
            case agedLe => exact Nat.le_trans hinv.agedLe heff_ge
            case nowBelowMax => exact by show eff.val < U64.max; have := hinv.nowBelowMax; omega
            case paths => exact hpaths'
            case ident4Clock => exact hinv.ident4Clock.advance heff_ge
            case ident4Deadline => exact hinv.ident4Deadline.trans (Nat.add_le_add_right heff_ge _)
            case sent4Ids => exact hinv.sent4Ids.advance heff_ge
            case pmtu => exact hinv.pmtu.withPaths hcache.2.2.1)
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
      hinv.sent4Ids.unique.append_atomic t hdg_at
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
      IpInvFrame.inv_frame hinv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .now] [.paths, .owed, .sent4]
          (by ip_frame_same [hpopPost.count_eq, hpopPost.size_eq])
          (by ip_frame_same)
          (by
            ip_frame_rest
            case owed => exact howes'
            case owedOk => exact fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx)
            case limitLeNow => exact Nat.le_trans hinv.limitLeNow heff_ge
            case agedLe => exact Nat.le_trans hinv.agedLe heff_ge
            case nowBelowMax => exact by show eff.val < U64.max; have := hinv.nowBelowMax; omega
            case paths => exact hpaths'
            case ident4Clock => exact hinv.ident4Clock.advance heff_ge
            case ident4Deadline => exact hinv.ident4Deadline.trans (Nat.add_le_add_right heff_ge _)
            case sent4Ids => exact (hinv.sent4Ids.advance heff_ge).append_atomic t hdg_at
            case pmtu => exact hinv.pmtu.withPaths hcache.2.2.1)
    exact ⟨s', out', q',
      { emit_eq := hemit, length_eq := hout_len, wire_eq := hout_wire, now_val := heff_val, count_eq := hcnt,
        reasm_eq := rfl, q_reasm_eq := rfl, owed_eq := rfl, step := hstep, inv := hinv' }⟩

/-- `Ip.unsent` drops the first owed frame `f` and gives `s'` at the same clock; the formal host steps to
`q'` with `rest` owed, related again. -/
structure UnsentPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  unsent_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why = ok s'
  now_eq : s'.host.now = s.host.now
  /-- The deferral is kept. -/
  deferred_eq : s'.deferred_at = s.deferred_at
  count_eq : s'.host.icmp.count = s.host.icmp.count
  reasm_eq : s'.reasm = s.reasm
  q_reasm_eq : q'.reasm = q.reasm
  owed_eq : q'.owed = rest
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outUnsent f (sendRefusalOf why)) q'
  inv : IpInv mem c e4 e6 g4 g6 s' q'

theorem unsent_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (howed : q.owed = f :: rest) :
    ∃ s' q', UnsentPost mem c e4 e6 g4 g6 s q now why f rest s' q' := by
  obtain ⟨q_icmp, hpopPost⟩ := pop_spec mem s.host.icmp f rest (howed ▸ hinv.owed)
  have hpop := hpopPost.run; have howes' := hpopPost.owes; have hcnt := hpopPost.count_eq
  have hsz := hpopPost.size_eq
  let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s with host := { s.host with icmp := q_icmp } }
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
    IpInvFrame.inv_frame hinv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen] [.owed]
        (by ip_frame_same [hpopPost.count_eq, hpopPost.size_eq])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case owed => exact howes'
          case owedOk => exact fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx))
  exact ⟨s', q',
    { unsent_eq := hunsent, now_eq := rfl, deferred_eq := rfl, count_eq := hcnt, reasm_eq := rfl, q_reasm_eq := rfl,
      owed_eq := rfl, step := hstep, inv := hinv' }⟩

/-- RFC 1122 3.4 `GET_MAXSIZES` API call (`Ip.max_sizes4`) refines `Whole.Step.maxSizes`. -/
theorem max_sizes4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (query : U32 × U32 × U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (aged : q.aged = s.host.now.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
          ans.1.val ans.2.val) q := by
  obtain ⟨hlo, hhi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  have hrecv : ({ hostOf c e4 e6 g4 g6 with
        emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 } : HostConfig).emtu4 =
      min (max s.reasm.data_max.val (s.host.config.mtu.val - 20)) 65515 + 20 := by
    have hdata := hinv.reasm.wf.dataMaxBound
    have hmtu : (hostOf c e4 e6 g4 g6).mtu4 = s.host.config.mtu.val := by
      rw [hcfg]
      simp only [hostOf, RfcFormIpReading.ipHostOf]
    simp only [hinv.reassemblyData4, Whole.emtu4Of, hmtu]
    rw [hcfg]
    omega
  have hsend : q.paths.sendLimit { hostOf c e4 e6 g4 g6 with
        emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 }
      ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
        s.host.config.mtu.val := by
    have h0 : q.paths.sendLimit (hostOf c e4 e6 g4 g6)
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
          s.host.config.mtu.val := by
      rw [sendLimit_hostOf, hcfg]
      rfl
    exact h0
  obtain ⟨entries, view, cache, floor, -⟩ := hinv.pmtu4
  obtain ⟨ans, hans, hspec⟩ := IpLayerPmtu.max_sizes4_observed mem s now query
    { hostOf c e4 e6 g4 g6 with emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 } q.paths
    (by rw [hcfg]; exact hlo) (by rw [hcfg]; exact hhi)
    (by rw [hcfg]; exact hinv.pmax.payload4) hrecv hsend
    entries view (fun row hmem hne => (floor row hmem hne).1)
  refine ⟨ans, hans, ?_, rfl⟩
  change Whole.MaxSizesWithPmtu4 _ _ (IpLayerPmtu.estimates4 q.pmtu4) _ _ _
  rw [cache, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N]
  exact hspec

/-- **Conversely**, a related log that can still be finished from `t` kept its deadlines, and no slot of
the table is past its deadline at `t`. -/
theorem not_overdue_of_recoverable
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts) (timed : IpLayerRuns.Timed H)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (q : Whole.State)
    (hH : H.now q.six = hostOf c e4 e6 g4 g6)
    (hrun : IpLayerRuns.Runs H ipChoices l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Nat)
    (hrec : (Whole.whole H ipChoices).Recoverable l t) :
    LogOnTime H l ∧ ¬ q.Overdue (hostOf c e4 e6 g4 g6) t := by
  rw [← hH]
  exact not_overdue_of_recoverable_sound H timed l q hrun (fun k r hm _ => hinv.sound k r hm) t hrec

/-- The `OnTime` obligation of a call whose events `es` are at `c` or untimed, from the related state
`(l, q0)` to the related state `(l ++ es, q)`. -/
theorem onTime_of_runs
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts) (timed : IpLayerRuns.Timed H)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s0 s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l es : List Whole.Ev) (q0 q : Whole.State)
    {c0 : Config} {e60 : List Cidr6}
    (hrun0 : IpLayerRuns.Runs H ipChoices l q0)
    (hinv0 : IpInv mem c0 e4 e60 g4 g6 s0 q0)
    (hH : H.now q.six = hostOf c e4 e6 g4 g6)
    (hrun : IpLayerRuns.Runs H ipChoices (l ++ es) q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Nat)
    (hat : (Whole.whole H ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.whole H ipChoices) l es t t :=
  onTime_of_runs_sound mem H timed c e4 e6 g4 g6 s l es q0 q hrun0 (fun k r hm _ => hinv0.sound k r hm) hH hrun
    hinv.toIpInv0 t hat

/-- The reassemblies of a held state that are not finished are those of the state without the held one. -/
theorem held_sound
    {l : List Whole.Ev} {q : Whole.State} {k : FictionetSpec.Ip.Host.Key}
    {r : FictionetSpec.Ip.Host.Reassembly} {n : Nat} {z : FictionetSpec.Ip.Host.Zero}
    {H : Whole.Hosts} (hrun : IpLayerRuns.Runs H ipChoices l q)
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
    (l : List Whole.Ev) (q : Whole.State)
    {H : Whole.Hosts} (hrun : IpLayerRuns.Runs H ipChoices l q)
    (hlog : LogOnTime H l)
    (hnil : q.owed = []) (hreasm : q.reasm = []) (hheld : q.held = none) :
    (Whole.whole H ipChoices).Finished l :=
  Whole.WholeFinished.finished
    { runs := hrun, owed_nil := hnil, reasm_nil := hreasm, held_none := hheld, on_time := hlog }

/-- A routed IPv4 send uses the ceiling exposed to the transport. Accepted
packets are whole, with the selected DF bit and Identification. An oversized request returns its size error. -/
theorem ipv4_send_current_path_rfc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (now : U64)
    (src dst : Std.Array U8 4#usize) (sizes : U32 × U32)
    (source : rq.source = .V4 src) (destination : rq.destination = .V4 dst)
    (minLink : 576 ≤ s.host.config.mtu.val) (maxLink : s.host.config.mtu.val ≤ 65535)
    (linkPayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20)
    (query : Ip.max_sizes4 mem s now
      (core.num.U32.from_be_bytes src, core.num.U32.from_be_bytes dst, rq.tos) = ok sizes)
    (probe : U32) (hprobe : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s { rq with payload := probe } = ok (.Now hprobe, s)) :
    (rq.payload.val > sizes.2.val →
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq =
        ok (.Never (.TooLarge sizes.2), s)) ∧
    (∀ hd, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
        mem s rq = ok (.Now hd, s) →
      ∀ (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (out sent : Slice U8),
        out.length = 20 + rq.payload.val →
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
          mem s now rq out = ok (s', sent) →
        ∃ d, Ipv4Encodes d (List.map (fun b : U8 => UInt8.ofBitVec b.bv) sent.val) ∧
          d.header.totalLength.toNat = out.length ∧
          d.header.totalLength.toNat ≤ sizes.2.val + 20 ∧
          d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
          let clock := if Machines.callNow now > s.host.now then Machines.callNow now else s.host.now
          Host.send_df4 mem { s.host with now := clock } rq.df_mode (core.num.U32.from_be_bytes dst) =
            ok (if d.header.df then Df.Set else Df.Clear) ∧
          (d.header.df = true → Ipv4Atomic d ∧ d.header.identification.toNat = 0 ∧
            s'.host.ident4 = s.host.ident4 ∧
            ∀ frags, ¬ Ipv4Fragmentation (sizes.2.val + 20) d frags) ∧
          (d.header.df = false → ∃ lifetime id,
            Host.identification_lifetime mem s.host = ok lifetime ∧
            id4.Identifications.take s.host.ident4
              ⟨core.num.U32.from_be_bytes src, core.num.U32.from_be_bytes dst, rq.protocol⟩
              clock lifetime = ok (some id, s'.host.ident4) ∧
            d.header.identification.toNat = id.val)) := by
  have capRun := IpLayerPmtu.max_sizes4_send_result query
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at route
  have routeRead : Host.header_for mem s.host { rq with payload := probe } = ok (.Now hprobe) := by
    obtain ⟨_, read, answer⟩ := Library.bind_ok_inv route
    cases Result.ok_injective answer
    exact read
  have refused := header_ipv4_path_oversize mem s rq src dst source destination probe hprobe
    routeRead sizes.2 capRun
  have refuses (large : rq.payload > sizes.2) :
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq =
        ok (.Never (.TooLarge sizes.2), s) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    rw [refused large, bind_ok]
  refine ⟨refuses, ?_⟩
  intro hd accepted s' out sent outLength wrapped
  have payloadFits : rq.payload.val ≤ sizes.2.val := by
    by_contra large
    have rejected := refuses (Nat.lt_of_not_ge large)
    simp only [accepted, Result.ok.injEq, Prod.mk.injEq] at rejected
    cases rejected.1
  have capFitsLink := IpLayerPmtu.payload_max4_le capRun
  rw [linkPayload] at capFitsLink
  have acceptedRead : Host.header_for mem s.host rq = ok (.Now hd) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at accepted
    obtain ⟨_, read, answer⟩ := Library.bind_ok_inv accepted
    cases Result.ok_injective answer
    exact read
  have ready := header_ipv4_ready mem s rq src dst source destination hd acceptedRead
  obtain ⟨d, encoded, total, mf, offset, selected, set, clear⟩ :=
    wrap_ipv4_admitted mem s s' rq now src dst out sent source destination ready
      (by omega) (by omega) wrapped
  refine ⟨d, encoded, total, by omega, mf, offset, selected, ?_, clear⟩
  intro df
  obtain ⟨zero, kept⟩ := set df
  exact ⟨⟨df, mf, offset⟩, zero, kept, fun _ fragmented =>
    Bool.noConfusion (df.symm.trans fragmented.1)⟩

/-- `Ip.want` gives `s'`, changing neither the clock, the owed queue's ring nor the reassemblies, related to
the same formal host. -/
structure WantPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  want_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s'
  now_eq : s'.host.now = s.host.now
  count_eq : s'.host.icmp.count = s.host.icmp.count
  reasm_eq : s'.reasm = s.reasm
  inv : IpInv mem c e4 e6 g4 g6 s' q

/-- `Ip.want` always succeeds and preserves `IpInv`, changing only retry deadlines. -/
theorem want_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (aged : q.aged = s.host.now.val) :
    ∃ s', WantPost mem c e4 e6 g4 g6 s q now rq s' := by
  obtain ⟨o, hho⟩ := header_spec mem c e4 e6 g4 g6 s q rq hinv aged
  have hhf : Host.header_for mem s.host rq = ok o := hho.header_eq
  cases o with
  | Now _ => exact ⟨s, { want_eq := by unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want; rw [call_time_eq, bind_ok, hhf, bind_ok]; simp, now_eq := rfl, count_eq := rfl, reasm_eq := rfl, inv := hinv }⟩
  | Never _ => exact ⟨s, { want_eq := by unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want; rw [call_time_eq, bind_ok, hhf, bind_ok]; simp, now_eq := rfl, count_eq := rfl, reasm_eq := rfl, inv := hinv }⟩
  | Later =>
    let state (ww deadline : U64) := { s with host :=
      { s.host with want_wake := ww, ident4_wake := deadline } }
    let onTime (d : U64) := d.val ≤ s.host.now.val + (hostOf c e4 e6 g4 g6).mdl
    suffices ∃ ww deadline, onTime deadline ∧
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq =
          ok (state ww deadline) by
      obtain ⟨ww, deadline, bound, run⟩ := this
      exact ⟨state ww deadline, {
        want_eq := run, now_eq := rfl, count_eq := rfl, reasm_eq := rfl,
        inv := IpInvFrame.inv_frame hinv [.wantWake, .ident4Wake] []
          (by ip_frame_same) (by ip_frame_same) (by ip_frame_rest; exact bound) }⟩
    let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
    have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    let fallback (deadline : U64) : Result (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
      let cut ← core.num.U64.MAX - 1000#u64
      if eff < cut then
        let ww ← eff + 1000#u64
        ok (state ww deadline)
      else ok (state 0#u64 deadline)
    have retry (deadline : U64) (bound : onTime deadline) :
        ∃ ww d, onTime d ∧ fallback deadline = ok (state ww d) := by
      obtain ⟨i, hi, hiv⟩ := ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1000#u64) (by decide))
      unfold fallback
      simp only [hi, bind_ok]
      split
      · rename_i hlt
        have hmax64 : core.num.U64.MAX.val = U64.max := by
          simp only [core.num.U64.MAX, U64.max, U64.numBits]; rfl
        have hi_val : i.val = U64.max - 1000 := by rw [hiv.1, hmax64]; rfl
        obtain ⟨i1, hi1, _⟩ := ok_of_spec
          (U64.add_spec (x := eff) (y := 1000#u64) (by
            have hltv : eff.val < i.val := hlt
            change eff.val + 1000 ≤ U64.max
            omega))
        exact ⟨i1, deadline, bound, by rw [hi1, bind_ok]⟩
      · exact ⟨0#u64, deadline, bound, rfl⟩
    let finish (deadline : U64) :=
      if eff < deadline then ok (state s.host.want_wake deadline) else fallback deadline
    have finishOk (deadline : U64) (bound : onTime deadline) :
        ∃ ww d, onTime d ∧ finish deadline = ok (state ww d) := by
      unfold finish
      split
      · exact ⟨s.host.want_wake, deadline, bound, rfl⟩
      · exact retry deadline bound
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    rw [call_time_eq, bind_ok, hhf, bind_ok]
    simp only [bind_ok, ↓reduceIte]
    rw [heff_ok, bind_ok]
    cases hs : rq.source with
    | V6 _ => exact retry s.host.ident4_wake hinv.ident4Deadline
    | V4 src =>
      cases hd : rq.destination with
      | V6 _ => exact retry s.host.ident4_wake hinv.ident4Deadline
      | V4 dst =>
        let dest := core.num.U32.from_be_bytes dst
        obtain ⟨o, wait⟩ := IpLayerId4.wait_total s.host.ident4
          ⟨core.num.U32.from_be_bytes src, dest, rq.protocol⟩ s.host.now
          (by simpa [U64.max_eq] using hinv.nowBelowMax)
        unfold dest at wait
        simp only [lift, bind_ok]
        rw [wait]
        cases o with
        | none =>
          simp only [bind_ok, uncurry_apply_pair]
          exact finishOk s.host.ident4_wake hinv.ident4Deadline
        | some wake =>
          obtain ⟨entries, cache, _⟩ := hinv.pmtu4
          obtain ⟨life, _, lifeVal⟩ := identification_lifetime_spec mem s.host
          rw [hinv.cfgEq] at lifeVal
          change life.val = (hostOf c e4 e6 g4 g6).mdl at lifeVal
          have wakeBound : onTime wake := by
            unfold onTime
            rw [← lifeVal]
            exact IpLayerId4.wait_bound _ _ _ life (by simpa [U64.max_eq] using hinv.nowBelowMax)
              (by rw [lifeVal]; exact hinv.ident4Clock) wait
          let choose (candidate : U64) :=
            if s.host.ident4_wake = 0#u64 then candidate
            else if candidate < s.host.ident4_wake then candidate else s.host.ident4_wake
          have chooseBound (candidate : U64) (le : candidate.val ≤ wake.val) :
              onTime (choose candidate) := by
            have candidateBound : onTime candidate := le.trans wakeBound
            unfold choose
            split_ifs <;> first | exact candidateBound | exact hinv.ident4Deadline
          have chooseOk (candidate : U64) :
              (if s.host.ident4_wake = 0#u64 then ok candidate
               else if candidate < s.host.ident4_wake then ok candidate else ok s.host.ident4_wake) =
                ok (choose candidate) := by unfold choose; split_ifs <;> rfl
          rcases capacities : s.host.path_mtu_entries with ⟨count, other⟩
          simp only [fictionet_interface_datagrams.DfMode.Insts.CoreCmpPartialEqDfMode.eq,
            bind_ok, uncurry_apply_pair]
          split
          · split
            · rename_i nonzero
              have positive : 0 < count.val := by
                by_contra! small
                have zero : count = 0#usize := UScalar.eq_of_val_eq (by change count.val = 0; omega)
                simp [zero] at nonzero
              obtain ⟨index, hash, bucket⟩ := IpLayerPmtu.bucket4_spec dest count positive
              have fits := cache.fits
              rw [capacities] at fits
              have inArena : index.val < entries.length :=
                Nat.lt_of_lt_of_le (by rw [bucket]; exact Nat.mod_lt _ positive) fits
              obtain ⟨path, read, _⟩ := ok_of_spec (Slice.index_usize_spec entries index inArena)
              rcases expiries : s.host.config.path_mtu_expiry_ms with ⟨expiry, _⟩
              simp only [dest] at hash
              let expires := core.num.U64.saturating_add path.set_at expiry
              have earlier : (if expires < wake then ok expires else ok wake) =
                  ok (if expires < wake then expires else wake) := by split <;> rfl
              unfold expires at earlier
              simp only [cache.read, bind_ok, hash, read, earlier, uncurry_apply_pair,
                chooseOk, ← capacities]
              exact finishOk _ (chooseBound (if expires < wake then expires else wake) (by
                split <;> scalar_tac))
            · simp only [bind_ok, uncurry_apply_pair, chooseOk, ← capacities]
              exact finishOk _ (chooseBound wake le_rfl)
          · simp only [bind_ok, uncurry_apply_pair, chooseOk, ← capacities]
            exact finishOk _ (chooseBound wake le_rfl)

end IpLayerSend

import StackProofs.Top.Glue.PollEntryIpNativeCapOps
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpNativePreparedUnsent
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted

/-!
Step-lifting across `q.six` for non-reconfiguring `IpEvolvedStep` traces,
plus `IpNativeCapPreparedFrameFits`, `emit`, `unsent`, and `deferred` for the
capacity-aware IPv6 relation across the full `68..65535` MTU range.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (SendRefusal)
open fictionet_interface_packets (Frame)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section CapPrepared

variable {R MB : Usize}

private theorem cap_prep_forall₂_snoc {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) :
    List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons h1 _ ih => exact .cons h1 ih

/-- Replacing `st.q.six` with any `realSix` that shares `held` and `defaultRouter`
preserves `st.hostConfig c₀`. -/
theorem _root_.IpLayerTop.IpEvolvedState.hostConfig_withSix
    (c₀ : Config) (st : IpEvolvedState) (realSix : Whole.Six)
    (hHeld : realSix.held = st.q.six.held)
    (hDef : realSix.defaultRouter = st.q.six.defaultRouter) :
    ({ st with q := { st.q with six := realSix } } : IpEvolvedState).hostConfig c₀ =
      st.hostConfig c₀ := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts Whole.Hosts.now
  dsimp only [hostsOfConfig]
  rw [hHeld, hDef]

/-- The events that keep `q.six` and that a run on another `six` repeats. The commits and the
settings calls are not among them. -/
def _root_.IpLayerTop.IpEvolvedEv.PreservesSix : IpEvolvedEv → Prop
  | .normal ev => ¬ ev.Reconfig
  | .routed .. => True
  | .taken .. => True
  | .routedWrap4 .. => True
  | .routedWrap6 .. => True
  | .configuredOut .. => True
  | .configuredOutUnsent .. => True
  | .configuredExpire4 .. => True
  | .commit .. => False
  | .setting .. => False
  | .configuredReconfig6 .. => False

/-- Any timed `IpEvolvedEv` automatically preserves `q.six`. -/
theorem _root_.IpLayerTop.IpEvolvedEv.preservesSix_of_time_some {c₀ : Config} {e : IpEvolvedEv} {t : Nat}
    (ht : ipEvolvedTime c₀ e = some t) : e.PreservesSix := by
  cases e with
  | normal ev =>
    intro hr
    cases ev <;> simp [Whole.Ev.Reconfig] at hr
    all_goals cases ht
  | routed _ _ _ _ => trivial
  | taken _ _ _ _ _ => trivial
  | routedWrap4 _ _ _ _ _ => trivial
  | routedWrap6 _ _ _ _ => trivial
  | configuredOut _ _ => trivial
  | configuredOutUnsent _ _ => trivial
  | configuredExpire4 _ _ _ => trivial
  | commit _ => cases ht
  | setting _ => cases ht
  | configuredReconfig6 _ _ _ _ _ => cases ht

/-- A step for an address taken in neither reads nor writes the IPv6 table but for what it holds. -/
theorem takenStep_lift_six {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (hStep : TakenStep wide cfg ipChoices q ev q') (realSix : Whole.Six) :
    q'.six = q.six ∧
      TakenStep wide cfg ipChoices { q with six := realSix } ev { q' with six := realSix } := by
  refine ⟨takenStep_six hStep, ?_⟩
  cases ev with
  | reject6 _ _ _ _ owe => obtain ⟨body, rfl⟩ := hStep; cases owe <;> exact ⟨body, rfl⟩
  | handBack6 _ _ _ _ owe => obtain ⟨body, rfl⟩ := hStep; cases owe <;> exact ⟨body, rfl⟩
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨r, n, z, body, code, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl⟩ := hStep
    cases owe <;> exact ⟨r, n, z, body, code, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl⟩
  | _ => exact (wholeStep_lift_six (takenStep_plain rfl hStep) realSix).2

/-- A counted step whose own step neither reads nor writes the IPv6 table but for what it holds is one
under any other table that holds the same. -/
private theorem countedIds4_lift_six {c₀ : Config} {step : Whole.State → Whole.Ev → Whole.State → Prop}
    {q q' : Whole.State} {ev : Whole.Ev} {realSix : Whole.Six}
    (lift : ∀ {a b : Whole.State}, step a ev b →
      b.six = a.six ∧ step { a with six := realSix } ev { b with six := realSix })
    (h : CountedIds4 c₀ step q ev q') :
    q'.six = q.six ∧ CountedIds4 c₀ step { q with six := realSix } ev { q' with six := realSix } := by
  obtain ⟨⟨q₁, one, rfl⟩, counted⟩ := h
  obtain ⟨same, moved⟩ := lift one
  exact ⟨same, ⟨_, moved, rfl⟩, counted⟩

/-- Lift a single `q.six`-preserving `IpEvolvedStep` across any `realSix`
sharing `held` and `defaultRouter`. -/
theorem ipEvolvedStep_lift_six
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv} {realSix : Whole.Six}
    (hPres : ev.PreservesSix)
    (hHeld : realSix.held = st.q.six.held)
    (hDef : realSix.defaultRouter = st.q.six.defaultRouter)
    (hStep : IpEvolvedStep c₀ st ev st') :
    st'.q.six = st.q.six ∧
      IpEvolvedStep c₀
        { st with q := { st.q with six := realSix } }
        ev
        { st' with q := { st'.q with six := realSix } } := by
  have hHc := IpEvolvedState.hostConfig_withSix c₀ st realSix hHeld hDef
  have hTaking {at_ : U64} {address : TakenAddress} {datagram : Option (List UInt8)}
      (taking : st.Taking c₀ at_ address datagram) :
      ({ st with q := { st.q with six := realSix } } : IpEvolvedState).Taking c₀ at_ address datagram := by
    refine ⟨taking.v4, fun a named => ?_, taking.source⟩
    obtain ⟨takes, free⟩ := taking.v6 a named
    refine ⟨?_, by rw [hHc]; exact free⟩
    unfold IpEvolvedState.takes6 at takes ⊢
    rw [hHeld]; exact takes
  cases ev with
  | normal e =>
    obtain ⟨⟨quiet, q', ⟨⟨q₁, hhs, same⟩, counted⟩, rfl⟩, -⟩ := hStep
    have hw : CountedIds4 c₀ (Whole.Step (st.hostConfig c₀) ipChoices) st.q e q' :=
      ⟨⟨q₁, (Whole.hostStep_iff hPres).1 hhs, same⟩, counted⟩
    obtain ⟨hq'Six, hw'⟩ := countedIds4_lift_six (realSix := realSix) (wholeStep_lift_six · realSix) hw
    refine ⟨hq'Six, IpEvolvedStep.counted quiet { q' with six := realSix } hPres ?_⟩
    change CountedIds4 c₀ (Whole.Step (({ st with q := { st.q with six := realSix } } : IpEvolvedState).hostConfig c₀)
      ipChoices) { st.q with six := realSix } e { q' with six := realSix }
    rw [hHc]; exact hw'
  | routed e lookupNow sg4 sg6 =>
    obtain ⟨quiet, hnr, htime, h4, h6, q', hw, rfl⟩ := hStep
    obtain ⟨hq'Six, hw'⟩ := countedIds4_lift_six (realSix := realSix) (wholeStep_lift_six · realSix) hw
    refine ⟨hq'Six, quiet, hnr, htime, h4, h6, { q' with six := realSix }, ?_, rfl⟩
    rw [hHc]; exact hw'
  | taken e lookup address sg4 sg6 =>
    obtain ⟨quiet, hnr, htime, htaking, h4, h6, q', hw, rfl⟩ := hStep
    obtain ⟨hq'Six, hw'⟩ := countedIds4_lift_six (realSix := realSix) (takenStep_lift_six · realSix) hw
    exact ⟨hq'Six, quiet, hnr, htime, hTaking htaking, h4, h6, { q' with six := realSix }, by rw [hHc]; exact hw', rfl⟩
  | routedWrap4 e lookupNow address sg4 redir =>
    obtain ⟨now, clock, req, hop, dg, fr, q', rfl, hln, ⟨at_, hat, htk⟩, h4, hrb, ⟨tr, hst, rfl⟩, rfl⟩ := hStep
    obtain ⟨htrSix, hst'⟩ := countedIds4_lift_six (realSix := realSix) (wholeStep_lift_six · realSix) hst
    refine ⟨htrSix, now, clock, req, hop, dg, fr, { { tr with paths := { tr.paths with routes := st.q.paths.routes } } with six := realSix },
      rfl, hln, ⟨at_, hat, hTaking htk⟩, h4, hrb, ⟨{ tr with six := realSix }, ?_, rfl⟩, rfl⟩
    rw [hHc]; exact hst'
  | routedWrap6 e lookupNow address sg6 =>
    obtain ⟨now, req, fr, q', rfl, hln, ⟨at_, hat, htk⟩, h6, ⟨tr, hst, rfl⟩, rfl⟩ := hStep
    obtain ⟨htrSix, hst'⟩ := wholeStep_lift_six hst realSix
    refine ⟨htrSix, now, req, fr, { { tr with paths := { tr.paths with routes := st.q.paths.routes } } with six := realSix },
      rfl, hln, ⟨at_, hat, hTaking htk⟩, h6, ⟨{ tr with six := realSix }, ?_, rfl⟩, rfl⟩
    rw [hHc]; exact hst'
  | configuredOut now f =>
    obtain ⟨rest, how, hlen, htos, h6, rfl⟩ := hStep
    refine ⟨rfl, rest, how, hlen, htos, ?_, rfl⟩
    rw [hHc]; exact h6
  | configuredOutUnsent f why =>
    obtain ⟨rest, how, hlen, htos, rfl⟩ := hStep
    exact ⟨rfl, rest, how, hlen, htos, rfl⟩
  | configuredExpire4 now k owe =>
    obtain ⟨r, hmem, hk4, htime, hunf, hbody, rfl⟩ := hStep
    refine ⟨rfl, r, hmem, hk4, htime, hunf, ?_, rfl⟩
    rw [hHc]; exact hbody
  | commit _ => exact False.elim hPres
  | setting _ => exact False.elim hPres
  | configuredReconfig6 _ _ _ _ _ => exact False.elim hPres

/-- Lift a finite run of `q.six`-preserving `IpEvolvedStep` events across
any `realSix` sharing `held` and `defaultRouter`. -/
theorem ipNativeEvolvedRuns_lift_six
    {c₀ : Config}
    {st st' : IpEvolvedState} {es : List IpEvolvedEv} {realSix : Whole.Six}
    (hPres : ∀ e ∈ es, e.PreservesSix)
    (hHeld : realSix.held = st.q.six.held)
    (hDef : realSix.defaultRouter = st.q.six.defaultRouter)
    (hRuns : Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) es st') :
    st'.q.six = st.q.six ∧
      Machines.Rfc.Runs (· = { st with q := { st.q with six := realSix } })
        (IpEvolvedStep c₀) es { st' with q := { st'.q with six := realSix } } := by
  induction hRuns with
  | nil hi => subst hi; exact ⟨rfl, .nil rfl⟩
  | @snoc pre s1 s2 e hpre hs ih =>
    obtain ⟨hs1Six, hpre'⟩ := ih (fun x hx => hPres x (List.mem_append_left _ hx))
    obtain ⟨hs2Six, hs'⟩ := ipEvolvedStep_lift_six
      (hPres e (List.mem_append_right _ (by simp)))
      (hHeld.trans (congrArg Whole.Six.held hs1Six.symm))
      (hDef.trans (congrArg Whole.Six.defaultRouter hs1Six.symm)) hs
    exact ⟨hs2Six.trans hs1Six, hpre'.snoc hs'⟩

/-- The prepared queue head fits the current IPv6 link and selected path limits
on `IpNativeCapEvolvedAt`. -/
def IpNativeCapPreparedFrameFits
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv) : Prop :=
  ∀ {c e4 e6 r4 r6 state}, IpNativeCapEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h state →
    ∀ frame rest, state.q.owed = frame :: rest →
      (decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6) = true →
        let cfg := state.q.cfg6 (state.hostConfig c₀)
        frame.bytes.length ≤ cfg.mtu6 ∧ frame.bytes.length ≤ state.q.paths.sendLimit cfg (Whole.key6 frame.bytes))

/-- At device MTUs up to 1280, the owed wire bound suffices for every IPv6 path. -/
theorem ipNativeCapPreparedFrameFits_of_mtu_le_1280
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (small : s.host.config.mtu.val ≤ 1280) :
    IpNativeCapPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h := by
  intro c e4 e6 r4 r6 state related frame rest queue _
  have bound := (related.inv.shadowInv.owedWire frame (by change frame ∈ state.q.owed; rw [queue]; exact List.mem_cons_self)).1
  have hCfg : s.host.config = c := related.inv.shadowInv.cfgEq
  have mtu : c.mtu.val ≤ 1280 := by rwa [hCfg] at small
  have fits := related.inv.shadowInv.paths.fitsCurrentLink6 (q := state.q) (k := Whole.key6 frame.bytes) rfl
    (le_min bound (bound.trans mtu)) related.inv.shadowInv.pmax.mtu6_floor related.inv.shadowInv.pmax.mtu6_le
  rw [related.hostConfig_eq]
  exact Nat.le_min.mp fits

/-- With the PMTU table aligned to the written clock, the native head check
certifies the model's link and path bounds on `IpNativeCapEvolvedAt`. -/
theorem ipNativeCapPreparedFrameFits_of_head_check
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {entries active : Slice Pmtu6}
    (read : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries)
    (prefixRead : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      entries { «end» := IpLayerPmtu.owedCount s.host } = ok active)
    (headFits : IpHeadFitsAt (ipMem R MB) s.host.icmp active s.host.payload_max.2
      s.host.now s.host.config.path_mtu_expiry_ms.2) :
    IpNativeCapPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h := by
  intro c e4 e6 r4 r6 state related frame rest queue ipv6
  have owed := queue ▸ related.inv.shadowInv.owed
  rcases headFits with empty | ⟨first, _, gotFirst, check, _⟩
  · have count : s.host.icmp.len.val = (frame :: rest).length := owed.frames_len.symm
    rw [empty] at count; simp at count
  obtain ⟨buffer, bufferRead, wire⟩ := first_bytes_spec (ipMem R MB) s.host.icmp frame rest owed
  have firstEq := Library.ok_inj (bufferRead.symm.trans gotFirst)
  subst first
  have length : buffer.length = frame.bytes.length := by rw [← wire, wire_length]
  obtain ⟨fixed, parsed, parses⟩ := ok_of_spec
    (Ipv6Write.ipv6_fixed_read ⟨fun _ => false, fun _ => true, fun _ => 0⟩ buffer)
  have decoded : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) buffer.val = frame.bytes := wire
  rw [decoded] at parses
  have is6 := decide_eq_true_eq.mp ipv6
  cases fixed with
  | none =>
    rcases parses with ⟨short, _⟩ | ⟨_, version⟩
    · omega
    · exact (version.2 (show v6Version frame.bytes = 6 from is6.2)).elim
  | some v6 =>
    obtain ⟨forty, _, _, _, _, _, destination⟩ := parses
    obtain ⟨stored, view, _, _, _⟩ := related.inv.shadowInv.pmtu
    have entriesEq := Library.ok_inj (view.read.symm.trans read)
    subst entries
    obtain ⟨_, otherRead, payloadRead, _⟩ :=
      IpLayerPmtu.owed_cache6_spec (ipMem R MB) (withShadowSix s e6).host stored view
    cases Library.ok_inj (otherRead.symm.trans prefixRead)
    obtain ⟨limit, limitRead, limitValue⟩ :=
      ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 related.inv.shadowInv.cfgOk).1
        related.inv.shadowInv.pmax related.inv.shadowInv.pmtu
        s.host.now (fun _ => related.aged) v6.destination (source6 frame.bytes) (trafficClass6 frame.bytes)
    simp only [parsed, bind_ok] at check
    have hPayRead := payloadRead v6.destination
    dsimp only [withShadowSix, withSixLimIp, withSixLimHost] at hPayRead
    change Host.payload_max6 (ipMem R MB) (withShadowSix s e6).host v6.destination = ok limit at limitRead
    dsimp only [withShadowSix, withSixLimIp, withSixLimHost] at limitRead
    rw [hPayRead, limitRead, bind_ok] at check
    simp only [lift, bind_ok] at check
    obtain ⟨total, added, checked⟩ := Library.bind_ok_inv check
    have totalValue := UScalar.add_equiv (UScalar.cast .Usize limit) 40#usize
    rw [added] at totalValue
    have accepted : buffer.length ≤ total.val := decide_eq_true_eq.mp (Library.ok_inj checked)
    have key : (⟨true, source6 frame.bytes, natBytes 16 v6.destination.val,
        trafficClass6 frame.bytes⟩ : PathKey) = Whole.key6 frame.bytes := by
      show _ = (⟨true, source6 frame.bytes, destination6 frame.bytes, trafficClass6 frame.bytes⟩ : PathKey)
      rw [IpLayerV6.destination6_eq frame.bytes forty, ← destination]
    rw [key] at limitValue
    have hLimVal : limit.val + 40 = min 65575
        (min (state.q.cfg6 (hostOf c e4 e6 state.groups4 state.groups6)).mtu6
          (state.q.paths.sendLimit (state.q.cfg6 (hostOf c e4 e6 state.groups4 state.groups6)) (Whole.key6 frame.bytes))) :=
      limitValue
    rw [related.hostConfig_eq]
    have totalSize : total.val = limit.val + 40 := by
      simpa only [U32.cast_Usize_val_eq, show (40#usize : Usize).val = 40 from rfl] using totalValue.2.1
    exact Nat.le_min.mp (show frame.bytes.length ≤ min (state.q.cfg6 (hostOf c e4 e6 state.groups4 state.groups6)).mtu6
      (state.q.paths.sendLimit (state.q.cfg6 (hostOf c e4 e6 state.groups4 state.groups6)) (Whole.key6 frame.bytes)) by omega)

/-- Consume the exact prepared head and record its emitted wire bytes on
`IpNativeCapEvolvedRel`, preserving `s'.host.six = s.host.six`. -/
theorem ipNativeCapEvolvedRel_prepared_emit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd))
    (fits : IpNativeCapPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h)
    (length : out.length = hd.len.val) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipTakes R MB).LayerInst.emit s now out = ok (s', out') ∧
      s'.host.six = s.host.six ∧
      IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, state, related⟩ := rel
  obtain ⟨candidate, read, empty, nonempty⟩ :=
    front_spec (ipMem R MB) s.host.icmp state.q.owed related.inv.shadowInv.owed
  have candidateEq := Library.ok_inj (read.symm.trans front)
  cases queue : state.q.owed with
  | nil => rw [empty queue] at candidateEq; cases candidateEq
  | cons frame rest =>
    obtain ⟨actual, actualEq, size, _, hop, _, tos, _⟩ := nonempty frame rest queue
    cases Option.some.inj (actualEq.symm.trans candidateEq)
    obtain ⟨icmp', out', pop⟩ :=
      pop_into_spec (ipMem R MB) s.host.icmp frame rest out (queue ▸ related.inv.shadowInv.owed) (length.trans size)
    obtain ⟨eff, _, tick⟩ := host_tick_val (ipMem R MB) s.host now
    have effVal := tick.eff_val
    have effClock : eff.val = r.clock l now := by
      rw [effVal]; simp only [Machines.Rfc.clock, Machines.callTime, r, related.now_eq]; exact Nat.max_comm _ _
    have effGe : s.host.now.val ≤ eff.val := by omega
    have hNowMax : s.host.now.val < U64.max := related.inv.shadowInv.nowBelowMax
    have effLt : eff.val < U64.max := by omega
    let s' : StackDriven.IpState R MB := { s with host := { s.host with now := eff, icmp := icmp' } }
    have ran : (ipTakes R MB).LayerInst.emit s now out = ok (s', out') := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      rw [tick.run, bind_ok, tick.host_eq]
      change (icmp.Icmp.pop_into (ipMem R MB) s.host.icmp out >>= fun (i, o) =>
        ok ({ s with host := { s.host with now := eff, icmp := i } }, o)) = ok (s', out')
      rw [pop.run, bind_tc_ok]
    let ipv6 := decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6)
    let sent6 := if ipv6 then state.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)]
      else state.q.sent6
    let q : Whole.State := { state.q with owed := rest, sent6 := sent6 }
    let qSh : Whole.State := withShadowQSix q s'.host.six e6
    let ev : IpEvolvedEv := .configuredOut eff.val frame
    have wireSize := related.inv.shadowInv.owedWire frame (by change frame ∈ state.q.owed; rw [queue]; simp)
    have mtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
    have step : IpEvolvedStep c₀ state ev { state with q := q } :=
      ⟨rest, queue, by simpa only [mtu] using wireSize.1, wireSize.2.1, fits related frame rest queue, rfl⟩
    have timed := related.inv.shadowInv.with_now effGe effLt
    have invSh : IpNativeEvolvedInv c e4 e6 r4 r6 state.groups4 state.groups6 (withShadowSix s' e6) qSh :=
      { timed with
        pmax := timed.pmax.frame rfl rfl rfl
        routeCache := ⟨timed.routeCache.last4_empty, timed.routeCache.last6_valid⟩
        owed := pop.owes
        icmpCountHalf := by simpa only [s', withShadowSix, pop.count_eq] using timed.icmpCountHalf
        icmpSizeMtu := by simpa only [s', withShadowSix, pop.size_eq] using timed.icmpSizeMtu
        icmpSizeMax := by simpa only [s', withShadowSix, pop.size_eq] using timed.icmpSizeMax
        owedWire := fun f member => timed.owedWire f (by change f ∈ state.q.owed; rw [queue]; exact List.mem_cons_of_mem _ member)
        ringFrozen := by simpa only [qSh, q, s', withShadowQSix, withShadowSix, pop.count_eq] using timed.ringFrozen }
    obtain ⟨keep4, keep6, agedSh, ageSh, agedInvSh, ageEq⟩ := invSh.age_step eff.val timed.agedLe le_rfl
    obtain ⟨hAgedSix, age⟩ := wholeStep_lift_six ageSh state.q.six
    let aged : Whole.State := { agedSh with six := state.q.six }
    let ageEvent : IpEvolvedEv := .normal (.age eff.val keep4 keep6)
    let after : IpEvolvedState := { state with q := aged }
    have sameConfig : ({ state with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 state.groups4 state.groups6 := by
      have h0 := related.hostConfig_eq
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts at h0 ⊢; exact h0
    have stepAge : IpEvolvedStep c₀ { state with q := q } ageEvent after :=
      (IpEvolvedStep.normal id aged (by simp [Whole.Ev.Reconfig]) (by
        change Whole.Step (({ state with q := q } : IpEvolvedState).hostConfig c₀)
          ipChoices q (.age eff.val keep4 keep6) aged
        rw [sameConfig]; exact age))
    have runs : Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        (l ++ [ev, ageEvent]) after := by
      rw [show l ++ [ev, ageEvent] = (l ++ [ev]) ++ [ageEvent] by simp]
      exact (related.runs.snoc step).snoc stepAge
    have fromStart : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev, ageEvent]) after :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
    have wire : RfcFormIpReading.ipReading.down (.unit hd.requested out'.val) (.frame frame) := by
      change frame = _; cases frame
      simp only [ipAddrOf_eq, IpLayerTop.ipWire_eq_wire, hop, tos, pop.out_wire]
    have history : Kept r RfcFormIpReading.ipReading (l ++ [ev, ageEvent])
        (h ++ [.down (.unit hd.requested out'.val)]) := by
      refine ⟨⟨_, fromStart⟩, ?_, ?_, ?_, ?_⟩
      · simpa [tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Rfc.ofSteps, ev, ageEvent,
          ipEvolvedBelow, Whole.whole, List.flatMap_append] using related.kept.below
      · simpa [tookAbove_append, tookAbove, r, ipNativeEvolvedRfc, Rfc.ofSteps, ev, ageEvent,
          ipEvolvedAbove, Whole.whole, List.flatMap_append] using related.kept.above
      · simpa [Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil, r,
          ipNativeEvolvedRfc, Rfc.ofSteps, ev, ageEvent, ipEvolvedUp, Whole.whole, List.flatMap_append] using related.kept.up
      · simpa [Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil, r,
          ipNativeEvolvedRfc, Rfc.ofSteps, ev, ageEvent, ipEvolvedDown, Whole.whole, List.flatMap_append] using
          cap_prep_forall₂_snoc related.kept.down wire
    have timeOut : r.time ev = some eff.val := rfl
    have timeAge : r.time ageEvent = some eff.val := rfl
    have atTime : r.At (r.clock l now) [ev, ageEvent] := by
      intro event member t timedEvent
      rcases List.mem_cons.mp member with rfl | member
      · simpa only [timeOut, Option.some.injEq, effClock] using timedEvent.symm
      · obtain rfl := List.mem_singleton.mp member
        simpa only [timeAge, Option.some.injEq, effClock] using timedEvent.symm
    have invCap : IpNativeCapInv c e4 e6 r4 r6 state.groups4 state.groups6 s' aged :=
      related.inv.of_shadowStep (s' := s') (qSh' := agedSh) rfl rfl hAgedSix agedInvSh
    refine ⟨s', out', [ev, ageEvent], ran, rfl, ⟨c, e4, e6, r4, r6, after, ?_⟩, atTime, ?_⟩
    · exact { related with
        places := related.places.kept (by keeps_places)
        runs := runs, inv := invCap, kept := history
        v6_entries := by
          change IpLayerV6.ReasmV6Inv (hostOf c e4 e6 state.groups4 state.groups6) agedSh.reasm
          have unchanged := congrArg Whole.State.reasm ageEq
          change agedSh.reasm = state.q.reasm at unchanged
          rw [unchanged]; exact related.v6_entries
        aged := by change agedSh.aged = eff.val; exact congrArg Whole.State.aged ageEq
        now_eq := by
          change eff.val = r.latest (l ++ [ev, ageEvent])
          have latest : r.latest [ev, ageEvent] = eff.val := by
            change r.latest ([ev] ++ [ageEvent]) = _
            rw [IpLayerTop.latest_append, latest_singleton_some _ _ _ timeOut,
              latest_singleton_some _ _ _ timeAge, Nat.max_self]
          rw [IpLayerTop.latest_append, latest, ← related.now_eq, Nat.max_eq_right effGe] }
    · exact ipNativeEvolved_onTime_of_runs related.runsInit
        (fun k a member _ => related.inv.shadowInv.sound k a member) fromStart agedInvSh.heldNone
        (agedInvSh.owedFits mtu) atTime

/-- Discard the prepared ICMP head on `IpNativeCapEvolvedRel`, recording its
request and refusal while preserving `s'.host.six = s.host.six`. -/
theorem ipNativeCapEvolvedRel_prepared_unsent
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd)) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.unsent s now why = ok s' ∧
      s'.host.six = s.host.six ∧
      IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, state, related⟩ := rel
  obtain ⟨candidate, read, empty, nonempty⟩ :=
    front_spec (ipMem R MB) s.host.icmp state.q.owed related.inv.shadowInv.owed
  have candidateEq := Library.ok_inj (read.symm.trans front)
  cases queue : state.q.owed with
  | nil => rw [empty queue] at candidateEq; cases candidateEq
  | cons frame rest =>
    obtain ⟨actual, actualEq, _, _, hop, bytes, tos, _⟩ := nonempty frame rest queue
    cases Option.some.inj (actualEq.symm.trans candidateEq)
    obtain ⟨icmp', pop⟩ := pop_spec (ipMem R MB) s.host.icmp frame rest (queue ▸ related.inv.shadowInv.owed)
    let s' : StackDriven.IpState R MB := { s with host := { s.host with icmp := icmp' } }
    let next : IpEvolvedState := { state with q := { state.q with owed := rest } }
    let ev : IpEvolvedEv := .configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why)
    have ran : (ipTakes R MB).LayerInst.unsent s now why = ok s' := by
      change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = _
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      rw [pop.run, bind_ok]
    have wireSize := related.inv.shadowInv.owedWire frame (by change frame ∈ state.q.owed; rw [queue]; simp)
    have mtu : c.mtu = c₀.mtu := by rw [related.cfgBase]
    have step : IpEvolvedStep c₀ state ev next :=
      ⟨rest, queue, by simpa only [mtu] using wireSize.1, wireSize.2.1, rfl⟩
    have runs := related.runs.snoc step
    have fromStart : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) next :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
    have invSh : IpNativeEvolvedInv c e4 e6 r4 r6 state.groups4 state.groups6 (withShadowSix s' e6) (withShadowQSix next.q s'.host.six e6) :=
      { related.inv.shadowInv with
        pmax := related.inv.shadowInv.pmax.frame rfl rfl rfl
        routeCache := ⟨related.inv.shadowInv.routeCache.last4_empty, related.inv.shadowInv.routeCache.last6_valid⟩
        owed := pop.owes
        icmpCountHalf := by simpa only [s', withShadowSix, pop.count_eq] using related.inv.shadowInv.icmpCountHalf
        icmpSizeMtu := by simpa only [s', withShadowSix, pop.size_eq] using related.inv.shadowInv.icmpSizeMtu
        icmpSizeMax := by simpa only [s', withShadowSix, pop.size_eq] using related.inv.shadowInv.icmpSizeMax
        owedWire := fun f member => related.inv.shadowInv.owedWire f (by change f ∈ state.q.owed; rw [queue]; exact List.mem_cons_of_mem _ member)
        ringFrozen := by simpa only [next, s', withShadowQSix, withShadowSix, pop.count_eq] using related.inv.shadowInv.ringFrozen }
    have invCap : IpNativeCapInv c e4 e6 r4 r6 state.groups4 state.groups6 s' next.q :=
      related.inv.of_shadowStep (s' := s') (qSh' := withShadowQSix next.q s'.host.six e6) rfl rfl rfl invSh
    have hNote : RfcFormIpReading.ipReading.down (.request hd.requested)
        (.request frame.nextHop frame.bytes.length frame.tos) := by
      simpa only [RfcFormIpReading.ipReading, ipAddrOf_eq] using
        And.intro hop.symm (And.intro bytes.symm tos.symm)
    have history : Kept r RfcFormIpReading.ipReading (l ++ [ev])
        (h ++ [.down (.request hd.requested), .unsent why]) := by
      refine ⟨⟨_, fromStart⟩, ?_, ?_, ?_, ?_⟩
      · simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
          Machines.Rfc.ofSteps, ev, ipEvolvedBelow, List.flatMap_append] using
          congrArg (· ++ [Whole.Below.unsent (RfcFormIpReading.ipSendRefusalOf why)]) related.kept.below
      · simpa [tookAbove_append, tookAbove, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ev,
          ipEvolvedAbove, List.flatMap_append] using related.kept.above
      · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil, r,
          ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ev, ipEvolvedUp, List.flatMap_append] using related.kept.up
      · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil, r,
          ipNativeEvolvedRfc, Machines.Rfc.ofSteps, ev, ipEvolvedDown, List.flatMap_append] using
          cap_prep_forall₂_snoc related.kept.down hNote
    have atTime : r.At (r.clock l now) [ev] := by
      intro event member t timed
      simp only [List.mem_singleton] at member; subst event; cases timed
    refine ⟨s', [ev], ran, rfl, ⟨c, e4, e6, r4, r6, next, ?_⟩, atTime, ?_⟩
    · exact { related with
        places := related.places.kept (by keeps_places)
        runs := runs, inv := invCap, kept := history
        now_eq := by
          change s.host.now.val = _
          rw [related.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero] }
    · exact ipNativeEvolved_onTime_of_runs related.runsInit
        (fun k a member _ => related.inv.shadowInv.sound k a member)
        fromStart related.inv.shadowInv.heldNone (invSh.owedFits mtu) atTime

/-- Native deferral updates retry state on `IpNativeCapEvolvedRel` without
mutating `host.six` or emitting an IP event. -/
theorem ipNativeCapEvolvedRel_prepared_deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (frame : fictionet_interface_packets.Frame U32)
    (rel : IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.deferred s now = ok s' ∧
      s'.host.six = s.host.six ∧
      DeferredThen r RfcFormIpReading.ipReading (IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
        s' l es h frame now ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨d, write, _⟩ := IpEffect.ip_deferred_effect (ipMem R MB) s now
  obtain ⟨c, e4, e6, r4, r6, state, post⟩ := rel
  let s' : StackDriven.IpState R MB := { s with deferred_at := d, retry := none }
  have hInv' : IpNativeCapInv c e4 e6 r4 r6 state.groups4 state.groups6 s' state.q :=
    post.inv.of_shadowStep (s' := s') (qSh' := withShadowQSix state.q s.host.six e6) rfl rfl rfl
      (post.inv.shadowInv.with_retry d none)
  refine ⟨s', [], write, rfl, ⟨?_, Or.inl (fun _ member => by cases member)⟩,
    (fun _ member => by cases member), fun hrec => by simpa using hrec⟩
  rw [List.append_nil]
  exact ⟨c, e4, e6, r4, r6, state, { post with
    inv := hInv'
    kept :=
      ⟨post.kept.allowed, by simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading] using post.kept.below,
        by simpa [tookAbove_append, tookAbove] using post.kept.above,
        by simpa [ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil] using post.kept.up,
        by simpa [downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil] using post.kept.down⟩ }⟩

end CapPrepared

end StackGlue.Poll

import LinkLayer.Effect.Prepare
import FictionetStack
import TcpLayer.Effect.Conn.Constants
import Link.Facts.Core
import Link.Facts.NdHost
import Ip.Facts.ProtoSpec
import IpLayer.Effect.ArenasFit
import IpLayer.Effect.HostNew
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import StackProofs.Lemmas.IpInvCfgFrame
import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Lemmas.V4.Refused
import IpLayer.Step.DropTo
import IpLayer.Step.Prepare
import IpLayer.Step.Send
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Failure
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Step.Nd.Core
import LinkLayer.Top.Nd.Bridge
import TcpProtoSpec
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Stack.Configure6

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- Native sync retains the host clock. Equal generations preserve the
entire stack; changed generations use the actual IPv6 configuration step. -/
theorem sync6_state_frame (s s' : Stack) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.sync6 s = ok (changed, s')) :
    (s'.ip.host.now = s.ip.host.now ∧
      (changed = false → s' = s) ∧
      (changed = true → Stack.configure6 s = ok s')) ∧
      s'.ip.reasm = s.ip.reasm ∧ s'.last_now = s.last_now ∧ s'.ip.deferred_at = s.ip.deferred_at := by
  unfold Stack.sync6 at run
  by_cases hg : s.link.nd.generation = s.generation
  · simp only [hg, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨⟨rfl, fun _ => rfl, fun h => Bool.noConfusion h⟩, rfl, rfl, rfl⟩
  · simp only [hg, ↓reduceIte] at run
    obtain ⟨configured, hconfigured, hret⟩ := (do_eq_ok_iff _ _ _).mp run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    have frame := configure6_state_frame s configured hlaws hconfigured
    exact ⟨⟨frame.1.1, fun h => Bool.noConfusion h, fun _ => hconfigured⟩, frame.2⟩

theorem sync6_queue_clock (s s' : Stack) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.sync6 s = ok (changed, s')) :
    s'.ip.host.now = s.ip.host.now ∧
      (changed = false → s' = s) ∧
      (changed = true → Stack.configure6 s = ok s') :=
  (sync6_state_frame s s' changed hlaws run).1

/-- A changed native synchronization has the exact configuration host
frame; unchanged synchronization keeps the entire original stack. -/
theorem sync6_host_frame (s s' : Stack) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.sync6 s = ok (changed, s')) :
    (changed = false → s' = s) ∧ (changed = true → Configure6HostFrame s s') := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed hlaws run
  exact ⟨unchanged, fun yes => (configure6_host_frame s s' hlaws (configured yes)).2.2.2.1⟩

/-- The actual sync either keeps the original queue or produces the
configuration step's exact filtered FIFO. -/
theorem sync6_owed_geometry (s s' : Stack) (changed : Bool) (frames : List StackBoundary.Frame)
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (owed : IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip.host.icmp frames)
    (countBound : s.ip.host.icmp.count.val + s.ip.host.icmp.count.val ≤ Usize.max)
    (noStatic : s.ip.host.routes6_len = 0#usize)
    (run : Stack.sync6 s = ok (changed, s')) :
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp
      (if changed then
        frames.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6
          (s'.ip.host.v6.val.take s'.ip.host.v6_len.val))
       else frames) ∧ s'.ip.host.icmp.count = s.ip.host.icmp.count ∧
       s'.ip.host.icmp.size = s.ip.host.icmp.size ∧ s'.ip.host.icmp.start = s.ip.host.icmp.start := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed laws run
  cases changed with
  | false =>
    rw [unchanged rfl]
    exact ⟨owed, rfl, rfl, rfl⟩
  | true => exact configure6_owed_geometry s s' frames laws owed countBound noStatic (configured rfl)

theorem sync6_owed_queue (s s' : Stack) (changed : Bool) (frames : List StackBoundary.Frame)
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (owed : IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip.host.icmp frames)
    (countBound : s.ip.host.icmp.count.val + s.ip.host.icmp.count.val ≤ Usize.max)
    (noStatic : s.ip.host.routes6_len = 0#usize)
    (run : Stack.sync6 s = ok (changed, s')) :
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp
      (if changed then frames.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6
        (s'.ip.host.v6.val.take s'.ip.host.v6_len.val)) else frames) :=
  (sync6_owed_geometry s s' changed frames laws owed countBound noStatic run).1

open FictionetSpec.Ip FictionetSpec.Ip.Host in
/-- Native synchronization yields the exact modeled FIFO and valid
routing state for its surviving frames. The changed branch resets IPv6
route entries and keeps the IPv4 Redirect and learned PMTU. -/
theorem sync6_owed_refines (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (run : Stack.sync6 s = ok (changed, s')) :
    let addresses := s'.ip.host.v6.val.take s'.ip.host.v6_len.val
    let frames := if changed then
      q.owed.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6 addresses)
      else q.owed
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp frames ∧
      IpLayerHost.PathsInv s'.ip.host.config (IpLayerHost.redirOf s'.ip.host)
        (if changed then { q.paths with routes := q.paths.routes.filter (fun e => !e.key.ipv6) } else q.paths) ∧
      ∀ f ∈ frames, IpLayerSend.OwedFrameOk s'.ip.host.config e4
        (if changed then addresses else e6) g4 g6 (IpLayerHost.redirOf s'.ip.host) f := by
  refine ⟨sync6_owed_queue s s' changed q.owed inv.memLaws inv.owed inv.icmpCountHalf inv.routes6Empty run, ?_⟩
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed inv.memLaws run
  cases changed with
  | false =>
    rw [unchanged rfl]
    simpa only [inv.cfgEq, Bool.false_eq_true, ↓reduceIte] using And.intro inv.paths inv.owedOk
  | true =>
    obtain ⟨_, _, _, gateway, _, _, _, _, config, _, _, _, _, redirect, _⟩ :=
      configure6_queue_clock s s' inv.memLaws (configured rfl)
    refine ⟨?_, ?_⟩
    · simpa only [config, inv.cfgEq, redirect, ↓reduceIte] using
        IpLayerHost.pathsInv_reconfigure6 c gateway (IpLayerHost.redirOf s.ip.host) q.paths inv.paths
    · intro f member
      obtain ⟨packet, pending, survives⟩ := List.mem_filterMap.mp member
      rw [config] at survives
      simp only [config, inv.cfgEq, redirect, ↓reduceIte]
      exact IpLayerDropTo.revalidate_frame6_owed_ok c e4 e6
        (s'.ip.host.v6.val.take s'.ip.host.v6_len.val) g4 g6
        (IpLayerHost.redirOf s.ip.host) q.paths inv.paths gateway packet f
        (inv.owedOk packet pending) survives

section Sync6Reassembly

open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerHost IpLayerReassemble IpLayerV6

/-- An actual assigned-address report refers to a valid native own address. -/
theorem link_assigned_query_valid {cfg : _root_.Link.Calls.Config}
    {link : LinkLayerState.ArrayLink} {q : _root_.Link.Calls.State}
    (inv : LinkLayerState.StateInv cfg link q) (address reported : U128)
    (run : fictionet_layer_link.discovery.Link.report LinkLayerState.Mem link address =
      ok (some (.Assigned reported))) :
    address ≠ 0#u128 ∧ address ≠ 1#u128 ∧ address.val / 2 ^ 120 ≠ 255 := by
  obtain ⟨report, result, reading⟩ := LinkLayerNdCore.report_spec inv address
  have same := Result.ok_injective (result.symm.trans run)
  subst report
  simp only [Option.map_some, LinkLayerState.readAddressReport] at reading
  unfold _root_.Link.Calls.State.reportOf at reading
  split at reading
  · rename_i assigned
    obtain ⟨current, present, matched⟩ := List.any_eq_true.mp assigned
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    have addressEq := matched.1
    rw [inv.own_eq] at present
    obtain ⟨own, present, mapped⟩ := List.mem_filterMap.mp present
    have valid : own.address ≠ 0#u128 ∧ own.address ≠ 1#u128 ∧
        own.address.val / 2 ^ 120 ≠ 255 := by
      obtain ⟨i, bound, elem⟩ := List.getElem_of_mem present
      have index : i < link.nd.own_len.val := by
        rw [List.length_take] at bound
        omega
      have get : link.nd.own.val[i]? = some own := by
        rw [← List.getElem?_take_of_lt index, List.getElem?_eq_getElem bound, elem]
      exact inv.own_nonzero i index own get
    cases state : own.state <;>
      simp only [state, Option.some.injEq, reduceCtorEq] at mapped
    all_goals
      subst current
      simp only [LinkLayerState.ip6Of_toList] at addressEq
      have sameAddress := LinkLayerState.bytes16_inj addressEq
      rw [← sameAddress]
      exact valid
  · cases found : q.dups.find? (fun d => d.1.toList == LinkLayerState.bytes16 address) <;>
      simp only [found, Option.some.injEq, reduceCtorEq] at reading

theorem link_assigned_address_valid {cfg : _root_.Link.Calls.Config}
    {link : LinkLayerState.ArrayLink} {q : _root_.Link.Calls.State}
    (inv : LinkLayerState.StateInv cfg link q) (address : U128)
    (run : fictionet_layer_link.discovery.Link.report LinkLayerState.Mem link address =
      ok (some (.Assigned address))) :
    address ≠ 0#u128 ∧ address ≠ 1#u128 ∧ address.val / 2 ^ 120 ≠ 255 :=
  link_assigned_query_valid inv address address run

/-- Every installed CIDR is selected by the actual address walk and satisfies
the input prefix bound and the Link own-address validity certificate. -/
theorem sync6_installed_addresses_valid (s s' : Stack) (changed : Bool)
    {cfg : _root_.Link.Calls.Config} {linkState : _root_.Link.Calls.State}
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (linkInv : LinkLayerState.StateInv cfg s.link linkState)
    (prefixes : ∀ e ∈ s.addrs6.val.take s.addrs6_len.val, e.«prefix».val ≤ 128)
    (run : Stack.sync6 s = ok (changed, s')) :
    changed = true → ∀ e ∈ s'.ip.host.v6.val.take s'.ip.host.v6_len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
  intro changedYes e present
  obtain ⟨_, _, configured⟩ := sync6_queue_clock s s' changed laws run
  have installed := (configure6_install_frame s s' laws (configured changedYes)).2.2.2.2.1
  obtain ⟨source, reported, receipt⟩ := installed e present
  obtain ⟨nonzero, nonloopback, nonmulticast⟩ := link_assigned_query_valid linkInv e.address reported receipt
  refine ⟨prefixes e source, nonmulticast, ?_, ?_⟩
  · intro zero
    apply nonzero
    apply UScalar.eq_of_val_eq
    exact zero
  · intro one
    apply nonloopback
    apply UScalar.eq_of_val_eq
    exact one

private theorem slotMatches_config_frame {cfg cfg' : HostConfig}
    {dataMax i : Nat} {bs : Slice U8} {slot : fictionet_layer_ip.reasm.Slot}
    {key : Key} {entry : Reassembly}
    (sameTimeout : timeout cfg' = timeout cfg)
    (sameIpv4 : destined4 cfg' = destined4 cfg)
    (matched : SlotMatches cfg dataMax bs i slot key entry) :
    SlotMatches cfg' dataMax bs i slot key entry where
  keyEq := matched.keyEq
  keyCanon := matched.keyCanon
  phaseMatch := matched.phaseMatch
  deadlineEq := by rw [sameTimeout]; exact matched.deadlineEq
  firstEq := matched.firstEq
  timeoutEq := by rw [sameTimeout]; exact matched.timeoutEq
  lastWitness := matched.lastWitness
  gathering := by
    intro active
    simpa only [sameIpv4] using matched.gathering active

private theorem reasmInv_config_frame {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {cfg cfg' : HostConfig}
    {reasm : fictionet_layer_ip.reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {table : List (Key × Reassembly)}
    (sameTimeout : timeout cfg' = timeout cfg)
    (sameIpv4 : destined4 cfg' = destined4 cfg)
    (matched : ReasmInv mem cfg reasm table) : ReasmInv mem cfg' reasm table where
  wf := matched.wf
  pairwise := matched.pairwise
  matchSlices := by
    intro slots bytes hslots hbytes
    obtain ⟨earliest, active, present⟩ := matched.matchSlices slots bytes hslots hbytes
    refine ⟨earliest, ?_, ?_⟩
    · intro i bound valid isActive
      obtain ⟨entry, member, entryMatch⟩ := active i bound valid isActive
      exact ⟨entry, member, slotMatches_config_frame sameTimeout sameIpv4 entryMatch⟩
    · intro key entry member
      obtain ⟨i, bound, valid, isActive, entryMatch⟩ := present key entry member
      exact ⟨i, bound, valid, isActive, slotMatches_config_frame sameTimeout sameIpv4 entryMatch⟩

/-- Actual synchronization preserves current slot matching and stored IPv6
facts. This does not assert that the newly installed configuration is valid. -/
theorem sync6_reasm_inv (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (stored : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (run : Stack.sync6 s = ok (changed, s')) :
    let addresses := if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6
    ReasmInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      (hostOf s'.ip.host.config e4 addresses g4 g6) s'.ip.reasm q.reasm ∧
      ReasmV6Stored (protocolConfig6 (hostOf s'.ip.host.config e4 addresses g4 g6)) q.reasm ∧
      s'.ip.host.now = s.ip.host.now ∧ s'.last_now = s.last_now := by
  obtain ⟨⟨clock, unchanged, configured⟩, reasm, watermark, -⟩ := sync6_state_frame s s' changed inv.memLaws run
  refine ⟨?_, stored, clock, watermark⟩
  rw [reasm]
  cases changed with
  | false =>
    rw [unchanged rfl, inv.cfgEq]
    exact inv.reasm
  | true =>
    obtain ⟨_, _, _, gateway, _, _, _, _, config, _⟩ :=
      configure6_queue_clock s s' inv.memLaws (configured rfl)
    refine reasmInv_config_frame (cfg := hostOf c e4 e6 g4 g6) ?_ ?_ inv.reasm
    · rw [config, inv.cfgEq]
      funext key
      cases key <;> rfl
    · rw [config, inv.cfgEq]
      rfl

/-- The native writer supplies every unchanged configuration field.
Address validity and IPv6 MTU support are separate missing validations. -/
theorem sync6_config_ok (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (run : Stack.sync6 s = ok (changed, s'))
    (addressesValid : changed = true → ∀ e ∈ s'.ip.host.v6.val.take s'.ip.host.v6_len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (ipv6Mtu : changed = true → s'.ip.host.v6.val.take s'.ip.host.v6_len.val ≠ [] → 1280 ≤ c.mtu.val) :
    ConfigOk s'.ip.host.config e4
      (if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6) g4 g6 := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed inv.memLaws run
  cases changed with
  | false =>
    rw [unchanged rfl, inv.cfgEq]
    exact inv.cfgOk
  | true =>
    obtain ⟨_, _, _, gateway, _, _, _, _, config, _⟩ :=
      configure6_queue_clock s s' inv.memLaws (configured rfl)
    rw [config, inv.cfgEq]
    obtain ⟨minimum, maximum, hop, reasm, any, valid4, _, groups4, groups6⟩ := inv.cfgOk
    refine ⟨?_, maximum, hop, reasm, any, valid4, addressesValid rfl, groups4, groups6⟩
    change (if s'.ip.host.v6.val.take s'.ip.host.v6_len.val = [] then 576 else 1280) ≤ c.mtu.val
    split_ifs with empty
    · split_ifs at minimum <;> omega
    · exact ipv6Mtu rfl empty

private theorem reasm_v4_expirable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128}
    {reasm : fictionet_layer_ip.reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {table : List (Key × Reassembly)}
    (valid : ConfigOk c e4 e6 g4 g6)
    (matched : ReasmInv mem (hostOf c e4 e6 g4 g6) reasm table) :
    ∀ key entry, (key, entry) ∈ table → (∃ source destination protocol ident,
      key = .v4 source destination protocol ident) →
      ∀ redir paths, PathsInv c redir paths →
        V4ExpirableWith (hostOf c e4 e6 g4 g6) paths (IpLayerSend.OwedFrameOk c e4 e6 g4 g6 redir) entry := by
  intro key entry member ⟨source, destination, protocol, ident, keyV4⟩ redir paths pathsOk
  obtain ⟨slots, bytes, hslots, hbytes, _⟩ := matched.wf.memSlices
  obtain ⟨_, _, present⟩ := matched.matchSlices slots bytes hslots hbytes
  obtain ⟨i, _, inSlots, _, entryMatch⟩ := present key entry member
  let slot := slots.val[i]'inSlots
  have version : slot.key.version = .V4 := by
    have keyed := entryMatch.keyEq
    rw [keyV4] at keyed
    unfold keyOf at keyed
    cases hv : slot.key.version with
    | V4 => rfl
    | V6 => rw [hv] at keyed; cases keyed
  have canonical := entryMatch.keyCanon
  change KeyCanonical slot.key at canonical
  unfold KeyCanonical at canonical
  rw [version] at canonical
  let src : U32 := UScalar.ofNatCore slot.key.source.val canonical.1
  let dst : U32 := UScalar.ofNatCore slot.key.destination.val canonical.2.1
  rcases entryMatch.phaseMatch with ⟨gathering, _⟩ | ⟨_, abandoned⟩
  · apply IpLayerV4.v4_expirable_of_zero c e4 e6 g4 g6 valid entry src dst slot.key.protocol ?_ redir paths pathsOk
    intro zero presentZero
    obtain ⟨_, _, _, stored⟩ := (entryMatch.gathering gathering).zero_kept zero presentZero
    rw [version] at stored
    obtain ⟨_, minHead, maxHead, _, header, _, trusted, offset, more, headLen, totalLen,
      srcBytes, dstBytes, addressed, proto, _⟩ := stored
    refine ⟨by rw [headLen]; exact header, trusted, offset, more, by omega, by omega, totalLen, ?_, ?_, addressed, proto⟩
    · change source4 zero.invoking = natBytes 4 (slot.key.source.val % 2 ^ 32) at srcBytes
      simpa only [src, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt canonical.1] using srcBytes
    · change destination4 zero.invoking = natBytes 4 (slot.key.destination.val % 2 ^ 32) at dstBytes
      simpa only [dst, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt canonical.2.1] using dstBytes
  · exact Or.inl (Or.inr (Or.inl abandoned))

/-- The current trusted native IPv4 slots supply their timeout-response
certificate under the separately validated current configuration. -/
theorem sync6_v4_expirable (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (stored : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (run : Stack.sync6 s = ok (changed, s'))
    (valid : ConfigOk s'.ip.host.config e4
      (if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6) g4 g6) :
    let addresses := if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6
    ∀ key entry, (key, entry) ∈ q.reasm → (∃ source destination protocol ident,
      key = .v4 source destination protocol ident) →
      ∀ redir paths, PathsInv s'.ip.host.config redir paths →
        V4ExpirableWith (hostOf s'.ip.host.config e4 addresses g4 g6) paths
          (IpLayerSend.OwedFrameOk s'.ip.host.config e4 addresses g4 g6 redir) entry :=
  reasm_v4_expirable valid (sync6_reasm_inv s s' changed inv stored run).1

/-- Actual synchronization supplies the current IP invariant once its new
IPv6 address validity and MTU requirements have independently been established.
No historical RFC run is changed or claimed here. -/
theorem sync6_post_inv (s s' : Stack) (changed : Bool)
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 c e4 e6 g4 g6 s.ip q)
    (stored : ReasmV6Stored (protocolConfig6 (hostOf c e4 e6 g4 g6)) q.reasm)
    (run : Stack.sync6 s = ok (changed, s'))
    (addressesValid : changed = true → ∀ e ∈ s'.ip.host.v6.val.take s'.ip.host.v6_len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (ipv6Mtu : changed = true → s'.ip.host.v6.val.take s'.ip.host.v6_len.val ≠ [] → 1280 ≤ c.mtu.val) :
    let addresses := if changed then s'.ip.host.v6.val.take s'.ip.host.v6_len.val else e6
    let post : Whole.State := { q with
      owed := if changed then q.owed.filterMap
        (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6 addresses) else q.owed
      paths := if changed then { q.paths with routes := q.paths.routes.filter (fun e => !e.key.ipv6) } else q.paths }
    IpLayerSend.IpInv IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      s'.ip.host.config e4 addresses g4 g6 s'.ip post ∧
      ReasmV6Stored (protocolConfig6 (hostOf s'.ip.host.config e4 addresses g4 g6)) post.reasm := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s s' changed inv.memLaws run
  cases changed with
  | false =>
    rw [unchanged rfl]
    simpa only [inv.cfgEq, Bool.false_eq_true, ↓reduceIte] using And.intro inv stored
  | true =>
    have four : (4#usize).val = 4 := by scalar_tac
    simp only [↓reduceIte]
    have valid := sync6_config_ok s s' true inv run addressesValid ipv6Mtu
    have shape := (sync6_host_frame s s' true inv.memLaws run).2 rfl
    obtain ⟨_, reasm, -, deferred⟩ := sync6_state_frame s s' true inv.memLaws run
    obtain ⟨_, _, host, gateway, _, _, _, addressCount, config, _, _, _, _, _, _, capacity, _⟩ :=
      configure6_queue_clock s s' inv.memLaws (configured rfl)
    have sameMtu : s'.ip.host.config.mtu = c.mtu := by rw [config, inv.cfgEq]
    have sameHop4 : hop4For s'.ip.host.config e4 = hop4For c e4 := by rw [config, inv.cfgEq]; rfl
    have sameLimit4 : FictionetSpec.Ip.Host.limit4
        (hostOf s'.ip.host.config e4 (s'.ip.host.v6.val.take s'.ip.host.v6_len.val) g4 g6) =
        FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) := by rw [config, inv.cfgEq]; rfl
    obtain ⟨owed, count, size, _⟩ := sync6_owed_geometry s s' true q.owed inv.memLaws inv.owed
      inv.icmpCountHalf inv.routes6Empty run
    obtain ⟨_, paths, owedOk⟩ := sync6_owed_refines s s' true inv run
    have sameExp : s'.ip.host.config.path_mtu_expiry_ms = s.ip.host.config.path_mtu_expiry_ms := by
      rw [config]
    have sameMtuHost : s'.ip.host.config.mtu = s.ip.host.config.mtu := by rw [config]
    refine ⟨IpInvFrame.inv_frame_cfg inv
      [.config, .v6, .v6Len, .last6, .last6Until, .icmpQueue, .icmpBytes, .icmpCount, .icmpSize, .icmpStart, .icmpLen]
      [.owed, .paths]
      (by
        intro p hp
        cases p <;> first
          | (exfalso; revert hp; decide)
          | (show _ = _; rw [shape])
          | (show _ = _; rw [reasm])
          | (show _ = _; rw [deferred]))
      (by
        intro p hp
        cases p <;> first
          | (exfalso; revert hp; decide)
          | rfl)
      (by
        ip_frame_rest
        case cfgOk => exact valid
        case pmax =>
          refine { payload4 := ?_, payload6 := ?_, mtu6_eq := ?_,
                   mtu6_floor := ?_, mtu6_le := ?_ }
          · have prior := inv.pmax.payload4
            rw [shape]
            simpa only [sameMtu, inv.cfgEq] using prior
          · have prior := inv.pmax.payload6
            rw [shape]
            simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hostOf_mtu6] at prior ⊢
            simpa only [sameMtu, inv.cfgEq] using prior
          · have prior := inv.pmax.mtu6_eq
            rw [shape]
            simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hostOf_mtu6, IpLayerPmtu.hostMtu6] at prior ⊢
            simpa only [sameMtu, inv.cfgEq] using prior
          · have prior := inv.pmax.mtu6_floor
            rw [shape]
            simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hostOf_mtu6] at prior ⊢
            simpa only [sameMtu, inv.cfgEq] using prior
          · have prior := inv.pmax.mtu6_le
            rw [shape]
            simp only [Whole.State.cfg6, HostConfig.withLinkMtu6, hostOf_mtu6] at prior ⊢
            simpa only [sameMtu, inv.cfgEq] using prior
        case addr6 =>
          refine ⟨s'.ip.host.v6.to_slice, rfl, ?_, by simp only [Std.Array.val_to_slice]⟩
          rw [addressCount]
          simpa only [Slice.length, Std.Array.val_to_slice, s'.ip.host.v6.property, four] using capacity
        case last4 => rw [shape, sameHop4]; exact inv.last4
        case last6 =>
          rw [shape]
          intro source destination hop impossible
          have contradiction := congrArg (fun value => value.2.2) impossible
          cases contradiction
        case reasm => exact (sync6_reasm_inv s s' true inv stored run).1
        case reasmV4Ok => exact sync6_v4_expirable s s' true (q := q) inv stored run valid
        case owed => exact owed
        case icmpCountHalf => rw [count]; exact inv.icmpCountHalf
        case icmpSizeMtu => rw [size, sameMtu]; exact inv.icmpSizeMtu
        case icmpSizeMax => rw [size]; exact inv.icmpSizeMax
        case owedOk => exact owedOk
        case paths => exact paths
        case anyIpOff => simpa only [config, inv.cfgEq] using inv.anyIpOff
        case expiry6Min => rw [sameExp, inv.cfgEq]; exact inv.expiry6Min
        case expiry4Min => rw [sameExp, inv.cfgEq]; exact inv.expiry4Min
        case ringFrozen => rw [count]; exact inv.ringFrozen
        case dataRoom => rw [reasm, sameLimit4]; exact inv.dataRoom
        case pmtu =>
          rw [sameMtu]
          exact IpInvFrame.pmtu6Related_of_host (by rw [shape]) (by rw [shape]) (by rw [shape])
            sameExp inv.pmtu
        case pmtu4 =>
          exact IpInvFrame.pmtu4Related_of_host (by rw [shape]) (by rw [shape]) (by rw [shape])
            sameMtuHost sameExp inv.pmtu4), stored⟩

end Sync6Reassembly

/-- Native IPv6 synchronization changes IP configuration but not Link. -/
theorem sync6_link_frame (s final : Stack) (changed : Bool)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (synced : Stack.sync6 s = ok (changed, final)) : final.link = s.link := by
  obtain ⟨_, unchanged, configured⟩ := sync6_queue_clock s final changed hlaws synced
  cases changed with
  | false => rw [unchanged rfl]
  | true => exact (configure6_queue_clock s final hlaws (configured rfl)).2.1


end StackDifftest

namespace StackEffect

theorem sync6_eq (self : Stack) :
    Stack.sync6 self = (
  do
    if self.link.nd.generation = self.generation
    then ok (false, self)
    else let self1 ← Stack.configure6 self
         ok (true, self1)) := by
  rfl

end StackEffect

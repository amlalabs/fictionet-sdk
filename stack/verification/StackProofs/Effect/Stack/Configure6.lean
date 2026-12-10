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
import StackProofs.Effect.Stack.Configure6Loop

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- The native IPv6 address walk keeps the pending ICMP FIFO and host
clock and IPv4 routing state, including when the address table is full. -/
private theorem configure6_loop_queue_clock
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (a : Std.Array fictionet_layer_ip.Cidr6 8#usize) (limit : Usize)
    (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize))
    (host host' : fictionet_layer_ip.Host IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)) (j : Usize)
    (hbound : host.v6_len.val ≤ 4)
    (run : Stack.configure6_loop a limit link host j = ok host') :
    host'.icmp = host.icmp ∧ host'.now = host.now ∧
      host'.config = host.config ∧ host'.v4 = host.v4 ∧ host'.v4_len = host.v4_len ∧
      host'.v6_len.val ≤ 4 ∧ host'.last4 = host.last4 ∧
      IpLayerHost.redirOf host' = IpLayerHost.redirOf host ∧ host'.routes6_len = host.routes6_len ∧
      host' = { host with v6 := host'.v6, v6_len := host'.v6_len } ∧
      (∀ e ∈ host'.v6.val.take host'.v6_len.val,
        e ∈ host.v6.val.take host.v6_len.val ∨
        (e ∈ a.val.take limit.val ∧ ∃ reported, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem
          link e.address = ok (some (.Assigned reported)))) := by
  generalize hd : limit.val - j.val = n
  induction n using Nat.strong_induction_on generalizing j host host' with
  | h n ih =>
    rw [StackEffect.configure6_loop_eq] at run
    by_cases hj : j < limit
    · simp only [hj, ↓reduceIte] at run
      obtain ⟨cidr, hcidr, run⟩ := (do_eq_ok_iff _ _ _).mp run
      have cidrMem : cidr ∈ a.val.take limit.val := by
        unfold Std.Array.index_usize at hcidr
        simp only [Std.Array.getElem?_Usize_eq] at hcidr
        cases found : a.val[j.val]? with
        | none => simp [found] at hcidr
        | some e =>
          simp only [found, ok.injEq] at hcidr
          subst e
          apply List.mem_of_getElem?
          rw [List.getElem?_take_of_lt (show j.val < limit.val from hj)]
          exact found
      obtain ⟨report, hreport, run⟩ := (do_eq_ok_iff _ _ _).mp run
      obtain ⟨assigned, hassigned, run⟩ := (do_eq_ok_iff _ _ _).mp run
      obtain ⟨host1, hhost1, run⟩ := (do_eq_ok_iff _ _ _).mp run
      have hframe : host1.icmp = host.icmp ∧ host1.now = host.now ∧
          host1.config = host.config ∧ host1.v4 = host.v4 ∧ host1.v4_len = host.v4_len ∧
          host1.v6_len.val ≤ 4 ∧ host1.last4 = host.last4 ∧
          IpLayerHost.redirOf host1 = IpLayerHost.redirOf host ∧ host1.routes6_len = host.routes6_len ∧
          host1 = { host with v6 := host1.v6, v6_len := host1.v6_len } ∧
          (∀ e ∈ host1.v6.val.take host1.v6_len.val,
            e ∈ host.v6.val.take host.v6_len.val ∨
            (e ∈ a.val.take limit.val ∧ ∃ reported, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem
              link e.address = ok (some (.Assigned reported)))) := by
        by_cases ha : assigned = true
        · simp only [ha, ↓reduceIte] at hhost1
          have receipt : ∃ reported, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem
              link cidr.address = ok (some (.Assigned reported)) := by
            rw [ha] at hassigned
            cases report with
            | none => simp at hassigned
            | some result =>
              cases result <;> simp at hassigned
              exact ⟨_, hreport⟩
          have haddr : ∃ s6,
              IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
              host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val =
                host.v6.val.take host.v6_len.val :=
            ⟨host.v6.to_slice, rfl, by
              have hf : (4#usize).val = 4 := by scalar_tac
              simpa only [Slice.length, Std.Array.val_to_slice, host.v6.property, hf] using hbound, by rw [Std.Array.val_to_slice]⟩
          obtain ⟨b, h1, hadd, fields, shape, readback⟩ :=
            IpLayerHost.host_add6_readback_spec IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 hlaws host _ cidr haddr
          obtain ⟨⟨hcfg, -⟩, hv4, hv4len, last4, -, -, -, hicmp, -, -, routes6, hnow,
            -, -, -, -, -, -, -, -, redirect, hfalse, htrue⟩ := fields
          rw [hadd, Std.bind_ok] at hhost1
          obtain rfl := Result.ok_injective hhost1
          refine ⟨hicmp, hnow, hcfg, hv4, hv4len, ?_, last4, redirect, routes6, shape, ?_⟩
          · cases hb : b with
            | false => rw [hfalse hb]; exact hbound
            | true =>
              obtain ⟨s6', href, hlen, -⟩ := htrue hb
              have he : s6' = h1.v6.to_slice := (Result.ok_injective href).symm
              rw [he] at hlen
              have hf : (4#usize).val = 4 := by scalar_tac
              simpa only [Slice.length, Std.Array.val_to_slice, h1.v6.property, hf] using hlen
          · cases hb : b with
            | false =>
              obtain ⟨s6', href, entries⟩ := readback hb
              have he : s6' = h1.v6.to_slice := (Result.ok_injective href).symm
              rw [he, Std.Array.val_to_slice] at entries
              intro e present
              exact Or.inl (entries ▸ present)
            | true =>
              obtain ⟨s6', href, _, entries⟩ := htrue hb
              have he : s6' = h1.v6.to_slice := (Result.ok_injective href).symm
              rw [he, Std.Array.val_to_slice] at entries
              intro e present
              rw [entries, List.mem_append, List.mem_singleton] at present
              rcases present with old | rfl
              · exact Or.inl old
              · exact Or.inr ⟨cidrMem, receipt⟩
        · simp only [ha] at hhost1
          obtain rfl := Result.ok_injective hhost1
          exact ⟨rfl, rfl, rfl, rfl, rfl, hbound, rfl, rfl, rfl, rfl, fun _ present => Or.inl present⟩
      obtain ⟨j2, hj2, tail⟩ := (do_eq_ok_iff _ _ _).mp run
      obtain ⟨j3, hj3, hjval⟩ := ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by
          clear hframe
          scalar_tac))
      rw [hj2] at hj3
      obtain rfl := Result.ok_injective hj3
      have hless : limit.val - j2.val < n := by
        have hjv : j.val < limit.val := hj
        have hone : (1#usize).val = 1 := by scalar_tac
        rw [hjval, hone]
        omega
      obtain ⟨icmp, clock, config, v4, v4Len, capacity, last4, redirect, routes6, shape, entries⟩ := hframe
      obtain ⟨hi, hn, hc, h4, h4len, hb, hlast4, hredirect, hroutes6, tailShape, tailEntries⟩ :=
        ih _ hless host1 host' j2 capacity tail rfl
      refine ⟨hi.trans icmp, hn.trans clock, hc.trans config, h4.trans v4,
        h4len.trans v4Len, hb, hlast4.trans last4, hredirect.trans redirect, hroutes6.trans routes6, ?_, ?_⟩
      · calc
          host' = { host1 with v6 := host'.v6, v6_len := host'.v6_len } := tailShape
          _ = { host with v6 := host'.v6, v6_len := host'.v6_len } := by rw [shape]
      · intro e present
        rcases tailEntries e present with prior | selected
        · exact entries e prior
        · exact Or.inr selected
    · simp only [hj, ↓reduceIte] at run
      obtain rfl := Result.ok_injective run
      exact ⟨rfl, rfl, rfl, rfl, rfl, hbound, rfl, rfl, rfl, rfl, fun _ present => Or.inl present⟩

/-- Native IPv6 reconfiguration installs the actual address walk and gateway
and runs the owed queue revalidation when the queue is nonempty. The clock,
IPv4 route cache and redirect survive both branches. -/
abbrev Configure6QueueFrame (s s' : Stack) : Prop :=
    s'.ip.host.now = s.ip.host.now ∧ s'.link = s.link ∧
    ∃ (host : fictionet_layer_ip.Host IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 40940#usize)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)) (gateway : U128),
      Stack.configure6_loop s.addrs6 s.addrs6_len s.link { s.ip.host with v6_len := 0#usize } 0#usize = ok host ∧
      (if s.gateway6 != 0#u128 then ok s.gateway6 else
        fictionet_layer_link.nd.Nd.default_router fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s.link.nd) = ok gateway ∧
      s'.ip.host.v6 = host.v6 ∧ s'.ip.host.v6_len = host.v6_len ∧
      s'.ip.host.config = { s.ip.host.config with gateway6 := gateway } ∧
      s'.ip.host.last4 = s.ip.host.last4 ∧ s'.ip.host.last6 = (0#u128, 0#u128, none) ∧
      s'.ip.host.last6_until = core.num.U64.MAX ∧ s'.generation = s.link.nd.generation ∧
      IpLayerHost.redirOf s'.ip.host = IpLayerHost.redirOf s.ip.host ∧
      host.icmp = s.ip.host.icmp ∧ host.v6_len.val ≤ 4 ∧
      host.routes6_len = s.ip.host.routes6_len ∧
      (let ready : fictionet_layer_ip.Host _ _ _ _ _ _ _ _ _ _ _ :=
         { host with
           config := { host.config with gateway6 := gateway }
           last6 := (0#u128, 0#u128, none)
           last6_until := core.num.U64.MAX }
       if s.ip.host.icmp.len != 0#usize then
         fictionet_layer_ip.Host.revalidate_owed6
           IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
           ready s.last_now = ok s'.ip.host
       else s'.ip.host = ready ∧ s'.ip.host.icmp = s.ip.host.icmp)

/-- Exact host fields changed by IPv6 synchronization. The queue result
and actual gateway remain specified by `Configure6QueueFrame`. -/
abbrev Configure6HostFrame (s s' : Stack) : Prop :=
  s'.ip.host = { s.ip.host with
    v6 := s'.ip.host.v6
    v6_len := s'.ip.host.v6_len
    config := s'.ip.host.config
    last6 := (0#u128, 0#u128, none)
    last6_until := core.num.U64.MAX
    icmp := s'.ip.host.icmp }

/-- The same native configuration walk preserves every host field outside
the actual address, gateway, IPv6 cache and owed queue updates. -/
theorem configure6_install_frame (s s' : Stack)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.configure6 s = ok s') :
    Configure6QueueFrame s s' ∧ s'.ip.reasm = s.ip.reasm ∧ s'.last_now = s.last_now ∧
      Configure6HostFrame s s' ∧
      (∀ e ∈ s'.ip.host.v6.val.take s'.ip.host.v6_len.val,
        e ∈ s.addrs6.val.take s.addrs6_len.val ∧ ∃ reported, fictionet_layer_link.discovery.Link.report LinkLayerState.Mem
          s.link e.address = ok (some (.Assigned reported))) ∧
      s'.ip.deferred_at = s.ip.deferred_at := by
  unfold Stack.configure6 at run
  obtain ⟨host, hloop, run⟩ := (do_eq_ok_iff _ _ _).mp run
  obtain ⟨⟨link, gateway⟩, hgateway, run⟩ := (do_eq_ok_iff _ _ _).mp run
  simp only [Std.uncurry_apply_pair] at run
  have hgw : link = s.link ∧
      (if s.gateway6 != 0#u128 then ok s.gateway6 else
        fictionet_layer_link.nd.Nd.default_router fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s.link.nd) = ok gateway := by
    by_cases hg : (s.gateway6 != 0#u128) = true
    · simp only [hg, ↓reduceIte] at hgateway ⊢
      obtain ⟨hl, he⟩ := Prod.mk.inj (Result.ok_injective hgateway)
      exact ⟨hl.symm, congrArg ok he⟩
    · simp only [hg] at hgateway ⊢
      obtain ⟨chosen, hchosen, hret⟩ := (do_eq_ok_iff _ _ _).mp hgateway
      obtain ⟨hl, he⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hl.symm, he ▸ hchosen⟩
  obtain ⟨icmp, clock, config, _, _, capacity, last4, redirect, routes6, hostShape, entries⟩ :=
    configure6_loop_queue_clock hlaws s.addrs6 s.addrs6_len s.link
      { s.ip.host with v6_len := 0#usize } host 0#usize (by scalar_tac) hloop
  obtain ⟨updated, queueRun, run⟩ := (do_eq_ok_iff _ _ _).mp run
  let ready : fictionet_layer_ip.Host _ _ _ _ _ _ _ _ _ _ _ :=
    { host with
      config := { host.config with gateway6 := gateway }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX }
  change (if host.icmp.len != 0#usize then
    fictionet_layer_ip.Host.revalidate_owed6 _ ready s.last_now else ok ready) = ok updated at queueRun
  rw [icmp] at queueRun
  have frame : updated = { ready with icmp := updated.icmp } := by
    by_cases pending : (s.ip.host.icmp.len != 0#usize) = true
    · simp only [pending, ↓reduceIte] at queueRun
      unfold fictionet_layer_ip.Host.revalidate_owed6 at queueRun
      simp only [Std.lift, Std.bind_ok] at queueRun
      obtain ⟨⟨metadata, bytes, count, size, start, len⟩, _, tail⟩ :=
        (do_eq_ok_iff _ _ _).mp queueRun
      rw [← Result.ok_injective tail]
    · simp only [pending] at queueRun
      obtain rfl := Result.ok_injective queueRun
      rfl
  obtain ⟨⟨v4, v6⟩, haddresses, run⟩ := (do_eq_ok_iff _ _ _).mp run
  simp only [Std.uncurry_apply_pair] at run
  iterate 20
    obtain ⟨value, hvalue, run⟩ := (do_eq_ok_iff _ _ _).mp run
  obtain ⟨_, _, run⟩ := (do_eq_ok_iff _ _ _).mp run
  simp only [Std.lift, Std.bind_ok] at run
  obtain rfl := Result.ok_injective run
  have completeFrame : updated = { s.ip.host with
      v6 := updated.v6, v6_len := updated.v6_len, config := updated.config,
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX, icmp := updated.icmp } := by
    rw [frame]
    dsimp only [ready]
    rw [hostShape]
  refine ⟨?_, rfl, rfl, completeFrame, ?_, rfl⟩
  rotate_left
  · intro e present
    rw [frame] at present
    change e ∈ host.v6.val.take host.v6_len.val at present
    rcases entries e present with old | selected
    · have zero : (0#usize).val = 0 := rfl
      simp only [zero, List.take_zero, List.not_mem_nil] at old
    · exact selected
  refine ⟨?_, hgw.1, host, gateway, hloop, hgw.2, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, icmp, capacity, routes6, ?_⟩
  · rw [frame]; exact clock
  · rw [frame]
  · rw [frame]
  · rw [frame]; change { host.config with gateway6 := gateway } = _
    rw [config]
  · rw [frame]; exact last4
  · rw [frame]
  · rw [frame]
  · rw [hgw.1]
  · rw [frame]; exact redirect
  · change if s.ip.host.icmp.len != 0#usize then
        fictionet_layer_ip.Host.revalidate_owed6 _ ready s.last_now = ok updated
      else updated = ready ∧ updated.icmp = s.ip.host.icmp
    by_cases pending : (s.ip.host.icmp.len != 0#usize) = true
    · simpa only [pending, ↓reduceIte] using queueRun
    · simp only [pending] at queueRun ⊢
      obtain rfl := Result.ok_injective queueRun
      exact ⟨rfl, icmp⟩

theorem configure6_host_frame (s s' : Stack)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.configure6 s = ok s') :
    Configure6QueueFrame s s' ∧ s'.ip.reasm = s.ip.reasm ∧ s'.last_now = s.last_now ∧
      Configure6HostFrame s s' ∧ s'.ip.deferred_at = s.ip.deferred_at := by
  obtain ⟨queue, reasm, clock, host, _, deferred⟩ := configure6_install_frame s s' hlaws run
  exact ⟨queue, reasm, clock, host, deferred⟩

theorem configure6_state_frame (s s' : Stack)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.configure6 s = ok s') :
    Configure6QueueFrame s s' ∧ s'.ip.reasm = s.ip.reasm ∧ s'.last_now = s.last_now ∧
      s'.ip.deferred_at = s.ip.deferred_at := by
  obtain ⟨queue, reasm, clock, _, deferred⟩ := configure6_host_frame s s' hlaws run
  exact ⟨queue, reasm, clock, deferred⟩

theorem configure6_queue_clock (s s' : Stack)
    (hlaws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (run : Stack.configure6 s = ok s') : Configure6QueueFrame s s' :=
  (configure6_state_frame s s' hlaws run).1

/-- The actual configurator owes exactly the surviving queued frames under its
new gateway and installed IPv6 addresses. -/
theorem configure6_owed_geometry (s s' : Stack) (frames : List StackBoundary.Frame)
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (owed : IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip.host.icmp frames)
    (countBound : s.ip.host.icmp.count.val + s.ip.host.icmp.count.val ≤ Usize.max)
    (noStatic : s.ip.host.routes6_len = 0#usize)
    (run : Stack.configure6 s = ok s') :
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp
      (frames.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6
        (s'.ip.host.v6.val.take s'.ip.host.v6_len.val))) ∧
      s'.ip.host.icmp.count = s.ip.host.icmp.count ∧ s'.ip.host.icmp.size = s.ip.host.icmp.size ∧
      s'.ip.host.icmp.start = s.ip.host.icmp.start := by
  obtain ⟨_, _, host, gateway, _, _, addresses, addressCount, config, _, _, _, _, _,
    queue, capacity, routes, queueRun⟩ := configure6_queue_clock s s' laws run
  let ready : fictionet_layer_ip.Host _ _ _ _ _ _ _ _ _ _ _ :=
    { host with
      config := { host.config with gateway6 := gateway }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX }
  let mem := IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
  have input : IpLayerQueue.Owes mem ready.icmp frames := by
    change IpLayerQueue.Owes mem host.icmp frames
    rw [queue]
    exact owed
  have room : ready.icmp.count.val + ready.icmp.count.val ≤ Usize.max := by
    change host.icmp.count.val + host.icmp.count.val ≤ Usize.max
    rw [queue]
    exact countBound
  have noRoutes : ready.routes6_len = 0#usize := routes.trans noStatic
  by_cases pending : (s.ip.host.icmp.len != 0#usize) = true
  · simp only [pending, ↓reduceIte] at queueRun
    have fits : ready.v6_len.val ≤ ready.v6.to_slice.length := by
      have four : (4#usize).val = 4 := by scalar_tac
      simpa only [ready, Slice.length, Std.Array.val_to_slice, host.v6.property, four] using capacity
    obtain ⟨updated, result, _, count, size, start, output⟩ := IpLayerDropTo.revalidate_owed6_spec
      mem laws ready s.last_now ready.v6.to_slice rfl fits noRoutes frames input room
    have same := Result.ok_injective (result.symm.trans queueRun)
    rw [same] at output count size start
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [addresses, addressCount, config]
      simpa only [ready, Std.Array.val_to_slice] using output
    · exact count.trans (congrArg fictionet_layer_ip.icmp.Icmp.count queue)
    · exact size.trans (congrArg fictionet_layer_ip.icmp.Icmp.size queue)
    · exact start.trans (congrArg fictionet_layer_ip.icmp.Icmp.start queue)
  · simp only [pending] at queueRun
    have zero : s.ip.host.icmp.len.val = 0 := by simpa using pending
    have empty : frames = [] := List.eq_nil_of_length_eq_zero (owed.frames_len.trans zero)
    rw [empty, List.filterMap_nil, queueRun.2]
    exact ⟨by simpa only [empty] using owed, rfl, rfl, rfl⟩

theorem configure6_owed_queue (s s' : Stack) (frames : List StackBoundary.Frame)
    (laws : IpLayerWire.MemLaws IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661)
    (owed : IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s.ip.host.icmp frames)
    (countBound : s.ip.host.icmp.count.val + s.ip.host.icmp.count.val ≤ Usize.max)
    (noStatic : s.ip.host.routes6_len = 0#usize)
    (run : Stack.configure6 s = ok s') :
    IpLayerQueue.Owes IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661 s'.ip.host.icmp
      (frames.filterMap (IpLayerDropTo.revalidate_frame6 s'.ip.host.config.gateway6
        (s'.ip.host.v6.val.take s'.ip.host.v6_len.val))) :=
  (configure6_owed_geometry s s' frames laws owed countBound noStatic run).1


end StackDifftest

namespace StackEffect

theorem configure6_eq (self : Stack) :
    Stack.configure6 self = (
  do
    let host ←
      Stack.configure6_loop self.addrs6 self.addrs6_len self.link
        { self.ip.host with v6_len := 0#usize } 0#usize
    let (link, i) ←
      if self.gateway6 != 0#u128
      then ok (self.link, self.gateway6)
      else
        do
        let i1 ←
          fictionet_layer_link.nd.Nd.default_router
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            self.link.nd
        ok (self.link, i1)
    let host1 ←
      if host.icmp.len != 0#usize
      then
        fictionet_layer_ip.Host.revalidate_owed6
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          {
            host
              with
              config := { host.config with gateway6 := i },
              last6 := (0#u128, 0#u128, none),
              last6_until := core.num.U64.MAX
          } self.last_now
      else
        ok
          {
            host
              with
              config := { host.config with gateway6 := i },
              last6 := (0#u128, 0#u128, none),
              last6_until := core.num.U64.MAX
          }
    let p ←
      Stack.first_addresses
        {
          self
            with
            generation := link.nd.generation,
            link,
            ip := { self.ip with host := host1 }
        }
    let a ←
      Stack.all_addresses
        {
          self
            with
            generation := link.nd.generation,
            sources := p,
            link,
            ip := { self.ip with host := host1 }
        }
    let s4 ←
      lift (core.num.Usize.saturating_sub host1.config.mtu
        fictionet_layer_ip.v4.HEADER)
    let b ←
      fictionet_layer_link.Link.ipv6_disabled
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        link
    let s6 ←
      if b
      then ok 0#usize
      else
        ok (core.num.Usize.saturating_sub host1.config.mtu
          fictionet_layer_ip.v6.HEADER)
    let (v4, v6) := p
    let base ← config_gen_hash v4 v6 s4 s6
    let gw4 ← lift (core.convert.num.FromU64U32.from host1.config.gateway4)
    let i1 ← rotl64 gw4 11#u32
    let i2 ← lift (UScalar.cast .U64 host1.config.gateway6)
    let i3 ← rotl64 i2 23#u32
    let i4 ← lift (i1 ^^^ i3)
    let i5 ← host1.config.gateway6 >>> 64#i32
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← rotl64 i6 41#u32
    let i8 ← lift (i4 ^^^ i7)
    let i9 ← rotl64 link.nd.generation 7#u32
    let i10 ← lift (i8 ^^^ i9)
    let i11 ← addresses_hash a
    let extra ← lift (i10 ^^^ i11)
    let i12 ← lift (base ^^^ extra)
    let i13 ← lift (i12 ||| 1#u64)
    let i14 ← AUX_GEN_BIT
    let i15 ← lift (~~~ i14)
    let i16 ← lift (i13 &&& i15)
    ok
      {
        self
          with
          config_gen := i16,
          generation := link.nd.generation,
          sources := p,
          addresses := a,
          sizes := (s4, s6),
          link,
          ip := { self.ip with host := host1 }
      }) := by
  rfl

end StackEffect

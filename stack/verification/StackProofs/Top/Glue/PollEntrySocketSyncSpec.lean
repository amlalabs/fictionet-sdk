import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollEgressUdpLive
import UdpLayer.Effect.Source4Of
import UdpLayer.Lemmas.Sim.Prepare

/-! Standalone typed UDP and TCP configuration calls for `InterfaceOf.sync_sockets_slow`,
their outer `Reach` API wrapper (`chainSocketSyncApi` / `openPollSocketSyncApi`),
real RFC/Sim preservation theorems for unchanged configuration and zero-send
reconfiguration, and narrow transition seams lifting through `PairInv`,
`ChainInv`, and `iface_reach_joined_recorded` without editing shared files. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section CallsAndApi

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- Typed UDP configuration operations performed inside `sync_sockets_slow`
beyond the existing `openPollApi` report-drain and unblock calls. -/
inductive UdpSyncCall (Addr : Type) where
  | setSources (source4 : U32) (source6 : U128) (addresses : Addr)
  | setSizes (size4_max : Usize) (size6_max : Usize)
  | checkSources

/-- Typed TCP configuration operation performed inside `sync_sockets_slow`. -/
inductive TcpSyncCall where
  | setDeviceMtu (mtu : U32)

/-- Combined transport configuration calls for `sync_sockets_slow`. None emits
an upward RFC answer event; each writes only its target transport layer. -/
inductive SocketSyncCall (Addr : Type) where
  | udp (call : UdpSyncCall Addr)
  | tcp (call : TcpSyncCall)

def runUdpSyncCall (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (state : UdpState) : UdpSyncCall Addr → Result UdpState
  | .setSources source4 source6 addresses => ok { state with source4, source6, addresses }
  | .setSizes size4_max size6_max => fictionet_layer_udp.Udp.set_sizes udpMem state size4_max size6_max
  | .checkSources => fictionet_layer_udp.Udp.check_sources udpMem state

def runTcpSyncCall (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (state : TcpState) : TcpSyncCall → Result TcpState
  | .setDeviceMtu mtu => fictionet_layer_tcp.Tcp.set_device_mtu tcpMem state mtu

/-- Generic outer API wrapper extending `api` on a `Chain` over a `Pair` with
one-way configuration calls on either half of the upper pair. -/
def chainPairSyncApi
    {L A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ KB Q A Q₁ Q₂ : Type}
    (runFirst : A₀ → Q₁ → Result A₀) (runSecond : B₀ → Q₂ → Result B₀)
    (api : Api (layer.Chain L (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂)
      (layer.Either Rq₁ Rq₂) Rq₀ N) Q A) :
    Api (layer.Chain L (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂)
      (layer.Either Rq₁ Rq₂) Rq₀ N) (Sum Q (Sum Q₁ Q₂)) (Sum A Unit) where
  admits state request := match request with | .inl q => api.admits state q | .inr _ => True
  call state now request := match request with
    | .inl q => do let (answer, next) ← api.call state now q; ok (.inl answer, next)
    | .inr (.inl req) => do
        let next ← runFirst state.upper.first req
        ok (.inr (), { state with upper := { state.upper with first := next } })
    | .inr (.inr req) => do
        let next ← runSecond state.upper.second req
        ok (.inr (), { state with upper := { state.upper with second := next } })

/-- Extend any joined-layer poll API with the typed transport configuration
calls of `sync_sockets_slow`, leaving Link, IP, pending reservations, and
pair numbers/turn/holder unchanged. -/
def chainSocketSyncApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (allowTcp : Bool := true) :
    Api Layers (Sum Q (SocketSyncCall Addr)) (Sum A Unit) where
  admits state request := match request with
    | .inl q => api.admits state q
    | .inr sync => if allowTcp then True else match sync with
      | .udp _ => True
      | .tcp _ => False
  call state now request := match request with
    | .inl q => do let (answer, next) ← api.call state now q; ok (.inl answer, next)
    | .inr (.udp req) => do
        let next ← runUdpSyncCall udp.fictionet_layer_udpmemoryMemoryInst state.upper.second req
        ok (.inr (), { state with upper := { state.upper with second := next } })
    | .inr (.tcp req) => do
        let next ← runTcpSyncCall tcp.fictionet_layer_tcpmemoryMemoryInst state.upper.first req
        ok (.inr (), { state with upper := { state.upper with first := next } })

abbrev openPollSocketSyncApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) (deviceMtu : U32) :=
  chainSocketSyncApi (R := R) (MB := MB) tcp udp (openPollApi tcp udp deviceMtu)

private theorem pollReach_map_call
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q₁ A₁ Q₂ A₂ : Type} {api₁ : Api Layers Q₁ A₁} {api₂ : Api Layers Q₂ A₂} {initial final : Layers}
    (lift : ∀ {before after tick q x}, api₁.admits before q → api₁.call before tick q = ok (x, after) →
      ∃ q' x', api₂.admits before q' ∧ api₂.call before tick q' = ok (x', after))
    (run : PollReach tcp udp api₁ initial final) : PollReach tcp udp api₂ initial final := by
  refine run.oneCall (P := PollReach tcp udp api₂ initial) .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused arrive backs refuse => exact .refused reached arrive backs refuse
  | release arrive release => exact .release reached arrive release
  | heldRefused arrive held backs refuse release => exact .heldRefused reached arrive held backs refuse release
  | @call _ request answer admitted returned =>
      obtain ⟨q', x', adm', ret'⟩ := lift admitted returned
      exact .call (now := tick) (q := q') (x := x') reached adm' ret'
  | pull e => exact .pull reached e
  | pulledRefused pull backs refuse => exact .pulledRefused reached pull backs refuse
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- Any trace in `api` lifts verbatim into `chainSocketSyncApi tcp udp api`. -/
theorem _root_.Machines.Calls.Reach.withSocketSyncCalls
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial final : Layers}
    (run : PollReach tcp udp api initial final) (allowTcp : Bool := true) :
    PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial final :=
  pollReach_map_call (fun {_ _ _ q x} adm ret => ⟨.inl q, .inl x, adm, by simp [chainSocketSyncApi, ret]⟩) run

/-- Embed a `chainSocketSyncApi` trace into the generic `chainPairSyncApi` trace. -/
theorem _root_.Machines.Calls.Reach.socketSync_to_pairSync
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial final : Layers}
    (run : PollReach tcp udp (chainSocketSyncApi tcp udp api) initial final) :
    PollReach tcp udp
      (chainPairSyncApi (runTcpSyncCall tcp.fictionet_layer_tcpmemoryMemoryInst)
        (runUdpSyncCall udp.fictionet_layer_udpmemoryMemoryInst) api)
      initial final :=
  pollReach_map_call (fun {_ _ _ q x} adm ret => match q with
    | .inl q0 => ⟨.inl q0, x, adm, ret⟩
    | .inr (.tcp tReq) => ⟨.inr (.inl tReq), x, trivial, ret⟩
    | .inr (.udp uReq) => ⟨.inr (.inr uReq), x, trivial, ret⟩) run

/-- A trace with TCP synchronization disabled embeds into a pair API with
any TCP sync runner, since every recorded sync request targets UDP. -/
theorem _root_.Machines.Calls.Reach.socketSyncWithoutTcp_to_pairSync
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A QTcp : Type} {api : Api Layers Q A} {initial final : Layers}
    (run : PollReach tcp udp (chainSocketSyncApi tcp udp api false) initial final)
    (runFirst : TcpState → QTcp → Result TcpState) :
    PollReach tcp udp
      (chainPairSyncApi runFirst (runUdpSyncCall udp.fictionet_layer_udpmemoryMemoryInst) api)
      initial final :=
  pollReach_map_call (fun {_ _ _ q x} adm ret => match q with
    | .inl q0 => ⟨.inl q0, x, adm, ret⟩
    | .inr (.tcp _) => False.elim adm
    | .inr (.udp uReq) => ⟨.inr (.inr uReq), x, trivial, ret⟩) run

theorem udp_set_sources_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {joined : Layers}
    (tick : U64) (source4 : U32) (source6 : U128) (addresses : Addr) (allowTcp : Bool := true) :
    PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) joined
      { joined with upper := { joined.upper with second := { joined.upper.second with source4, source6, addresses } } } :=
  Reach.call (now := tick) (q := .inr (.udp (.setSources source4 source6 addresses))) (x := .inr ())
    Reach.start (by cases allowTcp <;> trivial) (by simp [chainSocketSyncApi, runUdpSyncCall])

theorem udp_set_sizes_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {joined : Layers} {size4_max size6_max : Usize} {next : UdpState} (tick : U64)
    (run : fictionet_layer_udp.Udp.set_sizes udp.fictionet_layer_udpmemoryMemoryInst
      joined.upper.second size4_max size6_max = ok next) (allowTcp : Bool := true) :
    PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) joined
      { joined with upper := { joined.upper with second := next } } :=
  Reach.call (now := tick) (q := .inr (.udp (.setSizes size4_max size6_max))) (x := .inr ())
    Reach.start (by cases allowTcp <;> trivial) (by simp [chainSocketSyncApi, runUdpSyncCall, run])

theorem udp_check_sources_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {joined : Layers} {next : UdpState} (tick : U64)
    (run : fictionet_layer_udp.Udp.check_sources udp.fictionet_layer_udpmemoryMemoryInst
      joined.upper.second = ok next) (allowTcp : Bool := true) :
    PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) joined
      { joined with upper := { joined.upper with second := next } } :=
  Reach.call (now := tick) (q := .inr (.udp .checkSources)) (x := .inr ())
    Reach.start (by cases allowTcp <;> trivial) (by simp [chainSocketSyncApi, runUdpSyncCall, run])

theorem tcp_set_device_mtu_reaches_joined
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {joined : Layers} {mtu : U32} {next : TcpState} (tick : U64)
    (run : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      joined.upper.first mtu = ok next) :
    PollReach tcp udp (chainSocketSyncApi tcp udp api) joined
      { joined with upper := { joined.upper with first := next } } :=
  Reach.call (now := tick) (q := .inr (.tcp (.setDeviceMtu mtu))) (x := .inr ())
    Reach.start trivial (by simp [chainSocketSyncApi, runTcpSyncCall, run])

theorem tcp_set_device_mtu_unchanged_eq
    {tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O} {t t' : TcpState} {mtu : U32}
    (same : mtu = t.device_mtu) (run : fictionet_layer_tcp.Tcp.set_device_mtu tcpMem t mtu = ok t') : t' = t := by
  unfold fictionet_layer_tcp.Tcp.set_device_mtu at run; cases Library.ok_inj run; cases t; simp only [same]

end CallsAndApi

section RealRfcAndSim

variable {TM UM B G C O U P Rows Addr : Type}

/-- On a fixed-MTU interface (`mtu = deviceMtu`), `Tcp.set_device_mtu` is a
literal no-op on `OpenResolutionRelWithSettle`, needing zero RFC events and
zero history changes. (Only `mtu ≠ deviceMtu` hits the frozen `deviceMtu`
parameter of `ClockInv.device_mtu_eq` and `openResolutionFormWithSettle`.) -/
theorem tcp_set_device_mtu_same_keeps_rel
    {tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws tcpMem} {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu mtu : U32}
    {t t' : fictionet_layer_tcp.Tcp TM B G C O} {log : List TcpLayerTopJoin.TcpSettleEv}
    {h : List TcpLayerTopJoin.LayerEvSettle}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle tcpMem laws config key cookieKey deviceMtu t log h)
    (same : mtu = deviceMtu) (run : fictionet_layer_tcp.Tcp.set_device_mtu tcpMem t mtu = ok t') :
    t' = t ∧ TcpLayerTopJoin.OpenResolutionRelWithSettle tcpMem laws config key cookieKey deviceMtu t' log h := by
  have ⟨_, _, topInv, _, _, _, _⟩ := rel
  have eqState := tcp_set_device_mtu_unchanged_eq (same.trans topInv.clock_inv.device_mtu_eq.symm) run
  exact ⟨eqState, eqState ▸ rel⟩

/-- Replacing UDP's observed sources and addresses with values matching the
current `Cfg` preserves `UdpReportPullRel` with zero RFC events and unchanged history. -/
theorem udp_set_sources_same_keeps_rel
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {u : fictionet_layer_udp.Udp UM U P Rows Addr}
    {log : List UdpLayerTop.UdpPullEvent} {h : List UdpLayerTop.UdpPullHistoryItem}
    {v4 : U32} {v6 : U128} {addrs : Addr}
    (rel : UdpLayerTop.UdpReportPullRel udpMem c facts n u log h) (hv4 : v4 = c.s4) (hv6 : v6 = c.s6)
    (haddrs : UdpEffect.ReadsAs udpMem.AddressListInst addrs c.addrs) :
    UdpLayerTop.UdpReportPullRel udpMem c facts n
      { u with source4 := v4, source6 := v6, addresses := addrs } log h := by
  obtain ⟨kept, q, tagged, resRel, slotSound⟩ := rel
  exact ⟨kept, q, tagged, { resRel with sim := { resRel.sim with
    config := { resRel.sim.config with source4 := hv4, source6 := hv6, addresses := haddrs } } }, slotSound⟩

private theorem sim_zero_send_empty_tx
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {c : UdpLayerSim.Cfg}
    {u : fictionet_layer_udp.Udp UM U P Rows Addr} {q : Udp.Host.Run} {ups : List UdpLayerSim.Up'} {n : Usize}
    (sim : UdpLayerSim.Sim udpMem c u q ups n) (zeroSend : q.sending = []) :
    ∀ i sock, i.val < n.val →
      udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) → sock.tx.len = 0#usize := by
  intro i sock hlt hrow; obtain ⟨g, hpresent, _, hperm⟩ := sim.rows
  have hgi : g i.val = [] :=
    List.flatMap_eq_nil_iff.mp (List.perm_nil.mp (zeroSend ▸ hperm)) i.val (List.mem_range.mpr hlt)
  obtain ⟨_, _, _, htx⟩ := (hpresent i sock hlt hrow).tx
  rw [hgi] at htx; cases htx.sends; exact UScalar.eq_of_val_eq htx.view.len

private theorem source4_of_cfg_ok
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {c : UdpLayerSim.Cfg} {ad : Addr}
    (reads : UdpEffect.ReadsAs udpMem.AddressListInst ad c.addrs) (okCfg : UdpLayerSim.CfgOk c) :
    fictionet_layer_udp.source4_of udpMem.AddressListInst c.s4 ad = ok c.s4 := by
  rw [UdpEffect.source4_of_eq reads c.s4]; unfold UdpEffect.source4Of
  by_cases nz : c.s4 = 0#u32
  · have hcond : (c.s4 != 0#u32) = false := by simp [nz]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone : c.addrs.v4.val.find? UdpEffect.source4Test = none := by
      rw [List.find?_eq_none]; intro x hx; have hx0 := (okCfg.addrs4 x hx).2 nz; simp [UdpEffect.source4Test, hx0]
    rw [hnone, nz]; rfl
  · simp [bne_iff_ne.mpr nz]

private theorem check_sources_loop_keeps_resolution
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    (hM : UdpLayerRfc.Lawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRowsLaw : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hRows : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {l : UdpLayerTop.UdpBaseLog} {h : List UdpLayerTop.UdpBaseHistoryItem}
    {q : Udp.Host.RunWithResolution} {tagged : List (Usize × Udp.Host.PendingSend)}
    (base : fictionet_layer_udp.Udp UM U P Rows Addr) :
    ∀ t i out, fictionet_layer_udp.Udp.check_sources_loop udpMem t c.s4 c.s6 base.addresses n i = ok out →
      UdpLayerTop.ResolutionCallRel udpMem c facts n { base with rows := t } l h q tagged →
      UdpLayerTop.ResolutionCallRel udpMem c facts n { base with rows := out } l h q tagged := by
  apply fictionet_layer_udp.Udp.check_sources_loop.fixpoint_induct udpMem c.s4 c.s6 base.addresses n
    (motive := fun loop => ∀ t i out, loop t i = ok out →
      UdpLayerTop.ResolutionCallRel udpMem c facts n { base with rows := t } l h q tagged →
      UdpLayerTop.ResolutionCallRel udpMem c facts n { base with rows := out } l h q tagged)
  · exact Loop.answers_admissible2 _
  · intro loop ih t i out run rel; dsimp only at run; split at run
    · rename_i hlt; obtain ⟨⟨o, back⟩, hrm, run⟩ := Library.bind_ok_inv run
      obtain ⟨t2, hupd, run⟩ := Library.bind_ok_inv run; obtain ⟨i1, _, run⟩ := Library.bind_ok_inv run
      apply ih t2 i1 out run
      cases o with
      | none => cases Library.ok_inj hupd; rw [hRows.none_back t i back hrm]; exact rel
      | some sock =>
        obtain ⟨sock', hck, hupd⟩ := Library.bind_ok_inv hupd; cases Library.ok_inj hupd
        obtain ⟨g, hgEq, rowView⟩ := rel.row_witness; obtain ⟨oRead, _, hread, hmut⟩ := hRowsLaw.1 t i
        cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
        obtain ⟨sockSim, hckSim, hsim', hwait', hrows'⟩ :=
          UdpLayerSim.sim_check_source_from_rows udpMem hM hRows rel.sim rowView hlt hread hrm
        have hsockEq : sock' = sockSim := Library.ok_inj (hck.symm.trans hckSim); subst hsockEq
        have hlenEq : sock'.tx.len = sock.tx.len := PrefixUdp.checked_source_keeps_tx (mem := udpMem) hck
        have hwrite := (hRows.law.write t i sock back hrm sock').rows
        refine ⟨rel.run, rel.kept, hsim', rel.agrees, rel.queueMap, ?_, ?_, rel.tailsReady, ?_, ?_⟩
        · intro j sj hj hrowj hne
          change udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) j = ok (some sj) at hrowj
          rw [hwrite] at hrowj; by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj
            rw [hwait']; exact rel.heads j sock hj hread (by rwa [← hlenEq])
          · rw [ite_eq_right e] at hrowj; exact rel.heads j sj hj hrowj hne
        · intro j sj hj hrowj; rw [← hgEq j]; exact hrows'.1 j sj hj hrowj
        · intro entry mem; obtain ⟨hltE, sk, hsk⟩ := rel.tagPresent entry mem; refine ⟨hltE, ?_⟩
          by_cases e : entry.1 = i
          · exact ⟨sock', by change udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) entry.1 = _; rw [hwrite, ite_eq_left e]⟩
          · exact ⟨sk, by change udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) entry.1 = _; rw [hwrite, ite_eq_right e]; exact hsk⟩
        · intro j sj hj hrowj hzero
          change udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock')) j = ok (some sj) at hrowj
          rw [hwrite] at hrowj; by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj
            rw [hwait']; exact rel.emptyReady j sock hj hread (hlenEq.symm.trans hzero)
          · rw [ite_eq_right e] at hrowj; exact rel.emptyReady j sj hj hrowj hzero
    · cases Library.ok_inj run; exact rel

/-- Under the current `Cfg`, `Udp.check_sources` preserves the full
`UdpReportPullRel` (for arbitrary send queues) with zero RFC events and unchanged history. -/
theorem udp_check_sources_keeps_rel
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    (hM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {log : List UdpLayerTop.UdpPullEvent} {h : List UdpLayerTop.UdpPullHistoryItem}
    (rel : UdpLayerTop.UdpReportPullRel udpMem c facts n u log h)
    (run : fictionet_layer_udp.Udp.check_sources udpMem u = ok u') :
    UdpLayerTop.UdpReportPullRel udpMem c facts n u' log h := by
  obtain ⟨kept, q, tagged, resRel, slotSound⟩ := rel
  have hM' := UdpLayerRfc.Lawful.of_chain hM; have ⟨hagree, hwrite, hpast, hnone⟩ := hRows
  have hRows' : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨hagree, hwrite⟩, hpast, hnone⟩
  unfold fictionet_layer_udp.Udp.check_sources at run
  obtain ⟨s4', hs4', run⟩ := Library.bind_ok_inv run; obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hloop, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
  have hs4eq : s4' = c.s4 := by
    rw [resRel.sim.config.source4] at hs4'
    exact Library.ok_inj (hs4'.symm.trans (source4_of_cfg_ok resRel.sim.config.addresses resRel.sim.config.cfg_ok))
  have hcntEq : cnt = n := Library.ok_inj (hcnt.symm.trans resRel.sim.count)
  subst s4'; subst cnt; rw [resRel.sim.config.source6] at hloop
  have hres' := check_sources_loop_keeps_resolution hM' hRows hRows' u u.rows 0#usize out hloop resRel
  have huEq : ({ u with rows := out, source4 := c.s4 } : fictionet_layer_udp.Udp UM U P Rows Addr) =
      { u with rows := out } := by have h4 := resRel.sim.config.source4; cases u; dsimp only at h4; rw [← h4]
  rw [huEq]; exact ⟨kept, q, tagged, hres', slotSound⟩

/-- When every socket row has an empty send queue, `Udp.drop_unfit` is an exact no-op. -/
theorem udp_drop_unfit_zero_send_eq
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {n : Usize}
    (hcount : udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (hempty : ∀ i sock, i.val < n.val →
      udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) → sock.tx.len = 0#usize)
    (run : fictionet_layer_udp.Udp.drop_unfit udpMem u = ok u') : u' = u := by
  unfold fictionet_layer_udp.Udp.drop_unfit at run; obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  have hcntEq : cnt = n := Library.ok_inj (hcnt.symm.trans hcount); subst cnt
  obtain ⟨res, hloop, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
  have hstay : ∀ at_ res,
      fictionet_layer_udp.Udp.drop_unfit_loop udpMem u.rows u.turn u.chosen u.source4 u.source6 u.addresses
        u.size4_max u.size6_max u.send_error u.send_error_at u.ephemeral_key u.ephemeral_binds
        u.deferred_at u.bootstrap u.too_big u.config n at_ = ok res →
      res = (u.rows, u.turn, u.chosen, u.source4, u.source6, u.addresses, u.size4_max, u.size6_max,
        u.send_error, u.send_error_at, u.ephemeral_key, u.ephemeral_binds, u.deferred_at, u.bootstrap, u.too_big,
        u.config) := by
    apply fictionet_layer_udp.Udp.drop_unfit_loop.fixpoint_induct udpMem u.rows u.turn u.chosen
      u.source4 u.source6 u.addresses u.size4_max u.size6_max u.send_error u.send_error_at
      u.ephemeral_key u.ephemeral_binds u.deferred_at u.bootstrap u.too_big u.config n
      (motive := fun loop => ∀ at_ res, loop at_ = ok res →
        res = (u.rows, u.turn, u.chosen, u.source4, u.source6, u.addresses, u.size4_max, u.size6_max,
          u.send_error, u.send_error_at, u.ephemeral_key, u.ephemeral_binds, u.deferred_at, u.bootstrap, u.too_big,
          u.config))
    · exact Loop.answers_admissible1 _
    · intro loop ih at_ res hstep; dsimp only at hstep; split at hstep
      · rename_i hlt; obtain ⟨o2, hrow, hstep⟩ := Library.bind_ok_inv hstep
        cases o2 with
        | none => obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
        | some sock =>
          obtain ⟨b, _, hstep⟩ := Library.bind_ok_inv hstep; split at hstep
          · obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
          · obtain ⟨o3, hfront, hstep⟩ := Library.bind_ok_inv hstep
            have hfrontNone : o3 = none := by
              unfold fictionet_layer_udp.Queue.front at hfront
              simp only [hempty at_ sock hlt hrow, ↓reduceIte, ok.injEq] at hfront; exact hfront.symm
            subst o3; obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
      · exact (Library.ok_inj hstep).symm
  have hresEq := hstay 0#usize res hloop; subst res; cases u; rfl

/-- Under zero queued sends (`q.sending = []`) and no pending send error,
`Udp.set_sizes` with the current `c.z4, c.z6` is a literal no-op preserving
`UdpReportPullRel` with zero RFC events. -/
theorem udp_set_sizes_zero_send_keeps_rel
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {log : List UdpLayerTop.UdpPullEvent} {h : List UdpLayerTop.UdpPullHistoryItem} {z4 z6 : Usize}
    (rel : UdpLayerTop.UdpReportPullRel udpMem c facts n u log h)
    (zeroSend : ∀ q tagged, UdpLayerTop.StableCallRel udpMem c facts n u
      (UdpLayerTop.udpPullLog log) (UdpLayerTop.projectUdpHistory h) q tagged → q.udp.sending = [])
    (noErr : u.send_error = none) (hz4 : z4 = c.z4) (hz6 : z6 = c.z6)
    (run : fictionet_layer_udp.Udp.set_sizes udpMem u z4 z6 = ok u') :
    u' = u ∧ UdpLayerTop.UdpReportPullRel udpMem c facts n u' log h := by
  obtain ⟨kept, q, tagged, resRel, slotSound⟩ := rel
  have hSameSizes : ({ u with size4_max := z4, size6_max := z6, send_error := none } :
      fictionet_layer_udp.Udp UM U P Rows Addr) = u := by
    have h4 := resRel.sim.config.size4_max; have h6 := resRel.sim.config.size6_max
    cases u; dsimp only at h4 h6 noErr; rw [hz4, hz6, ← h4, ← h6, ← noErr]
  unfold fictionet_layer_udp.Udp.set_sizes at run
  simp only [noErr, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
  rw [hSameSizes] at run
  have huEq := udp_drop_unfit_zero_send_eq resRel.sim.count
    (sim_zero_send_empty_tx resRel.sim (zeroSend q tagged ⟨resRel, slotSound⟩)) run
  exact ⟨huEq, huEq ▸ ⟨kept, q, tagged, resRel, slotSound⟩⟩

/-- Exact dynamic `Sim` transition `c → c'` for zero-send UDP reconfiguration
(`setSources` → `setSizes` → `checkSources`) when `u.send_error = none` and
`q.sending = []`. Isolates the exact remaining frozen-config blocker:
`Udp.Host.formWithResolution Msg facts` fixes a single static `facts`. -/
theorem udp_zero_send_reconfig_sim
    {udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    (hM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c c' : UdpLayerSim.Cfg} {u u1 u2 : fictionet_layer_udp.Udp UM U P Rows Addr}
    {q : Udp.Host.Run} {ups : List UdpLayerSim.Up'} {n : Usize}
    (sim : UdpLayerSim.Sim udpMem c u q ups n) (zeroSend : q.sending = []) (noErr : u.send_error = none)
    {v4 : U32} {v6 : U128} {addrs : Addr} {z4 z6 : Usize}
    (hcap : c'.cap = c.cap) (heph : c'.ephemeralKey = c.ephemeralKey)
    (hslots : c'.slotCount = c.slotCount) (hboot : c'.boot = c.boot)
    (hcfg' : UdpLayerSim.CfgOk c') (hs4' : c'.s4 = UdpEffect.source4Of v4 c'.addrs)
    (hs6' : c'.s6 = v6) (hz4' : c'.z4 = z4) (hz6' : c'.z6 = z6)
    (hreads' : UdpEffect.ReadsAs udpMem.AddressListInst addrs c'.addrs)
    (hsizes : fictionet_layer_udp.Udp.set_sizes udpMem { u with source4 := v4, source6 := v6, addresses := addrs } z4 z6 = ok u1)
    (hcheck : fictionet_layer_udp.Udp.check_sources udpMem u1 = ok u2) :
    UdpLayerSim.Sim udpMem c' u2 q ups n := by
  have hAllEmpty := sim_zero_send_empty_tx sim zeroSend
  unfold fictionet_layer_udp.Udp.set_sizes at hsizes
  simp only [noErr, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hsizes
  let uMid : fictionet_layer_udp.Udp UM U P Rows Addr :=
    { u with source4 := v4, source6 := v6, addresses := addrs, size4_max := z4, size6_max := z6, send_error := none }
  have hu1Eq : u1 = uMid := udp_drop_unfit_zero_send_eq (u := uMid) sim.count hAllEmpty hsizes
  subst u1
  let uPre : fictionet_layer_udp.Udp UM U P Rows Addr :=
    { u with source4 := c'.s4, source6 := v6, addresses := addrs, size4_max := z4, size6_max := z6, send_error := none }
  have hSimPre : UdpLayerSim.Sim udpMem c' uPre q ups n := by
    refine
      { config := ⟨rfl, hs6'.symm, hz4'.symm, hz6'.symm, hreads', Or.inl rfl, hcfg'⟩
        ephemeral := by rw [heph]; exact sim.ephemeral
        count := sim.count, slots := by rw [hslots]; exact sim.slots
        ports := sim.ports, nodup := sim.nodup, apart := sim.apart
        heldPorts := sim.heldPorts, errs := by rw [sim.errs, noErr], sentBound := sim.sentBound
        rows := ?_, far := sim.far
        boot := ⟨by rw [hboot]; exact sim.boot.mode,
          fun p => by
            rw [sim.boot.ports p]
            exact ⟨fun ⟨i, sk, hb, hp⟩ => ⟨i, sk, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hboot.trans hb.boot⟩, hp⟩,
                   fun ⟨i, sk, hb, hp⟩ => ⟨i, sk, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hboot.symm.trans hb.boot⟩, hp⟩⟩,
          sim.boot.acquiring⟩
        bootstrapMode := by rw [hboot]; exact sim.bootstrapMode }
    obtain ⟨g, hpresent, habsent, hperm⟩ := sim.rows
    refine ⟨g, fun i sock hlt hrow => ?_, habsent, hperm⟩
    have hgi : g i.val = [] :=
      List.flatMap_eq_nil_iff.mp (List.perm_nil.mp (zeroSend ▸ hperm)) i.val (List.mem_range.mpr hlt)
    have hr := hpresent i sock hlt hrow
    obtain ⟨esR, metR, payR, hrx⟩ := hr.rx; obtain ⟨_, metT, payT, htx⟩ := hr.tx
    rw [hgi] at htx ⊢; cases htx.sends
    exact { handle := hr.handle
            rx := ⟨esR, metR, payR, ⟨hrx.view, hcap ▸ hrx.cap, hrx.datagrams, hrx.unbound, hrx.held⟩⟩
            tx := ⟨[], metT, payT, ⟨htx.view, hcap ▸ htx.cap, .nil⟩⟩ }
  have hM' := UdpLayerRfc.Lawful.of_chain hM; have ⟨hagree, hwrite, hpast, hnone⟩ := hRows
  have hRows' : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨hagree, hwrite⟩, hpast, hnone⟩
  unfold fictionet_layer_udp.Udp.check_sources at hcheck
  obtain ⟨s4Out, hs4Out, hcheck⟩ := Library.bind_ok_inv hcheck
  obtain ⟨cnt, hcnt, hcheck⟩ := Library.bind_ok_inv hcheck
  obtain ⟨out, hloop, hcheck⟩ := Library.bind_ok_inv hcheck; cases Library.ok_inj hcheck
  have hs4eq : s4Out = c'.s4 := by
    rw [UdpEffect.source4_of_eq hreads' v4] at hs4Out; exact (Library.ok_inj hs4Out).symm.trans hs4'.symm
  have hcntEq : cnt = n := Library.ok_inj (hcnt.symm.trans sim.count); subst s4Out; subst cnt
  have hloopSim : ∀ t i out, fictionet_layer_udp.Udp.check_sources_loop udpMem t c'.s4 v6 addrs n i = ok out →
      UdpLayerSim.Sim udpMem c' { uPre with rows := t } q ups n →
      UdpLayerSim.Sim udpMem c' { uPre with rows := out } q ups n := by
    apply fictionet_layer_udp.Udp.check_sources_loop.fixpoint_induct udpMem c'.s4 v6 addrs n
      (motive := fun loop => ∀ t i out, loop t i = ok out →
        UdpLayerSim.Sim udpMem c' { uPre with rows := t } q ups n →
        UdpLayerSim.Sim udpMem c' { uPre with rows := out } q ups n)
    · exact Loop.answers_admissible2 _
    · intro loop ih t i out run hsimCur; dsimp only at run; split at run
      · rename_i hlt; obtain ⟨⟨o, back⟩, hrm, run⟩ := Library.bind_ok_inv run
        obtain ⟨t2, hupd, run⟩ := Library.bind_ok_inv run; obtain ⟨i1, _, run⟩ := Library.bind_ok_inv run
        apply ih t2 i1 out run
        cases o with
        | none => cases Library.ok_inj hupd; rw [hRows'.none_back t i back hrm]; exact hsimCur
        | some sock =>
          obtain ⟨sock', hck, hupd⟩ := Library.bind_ok_inv hupd; cases Library.ok_inj hupd
          obtain ⟨oRead, _, hread, hmut⟩ := hRows.1 t i
          cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
          obtain ⟨sockSim, hckSim, hsimNext⟩ := UdpLayerSim.sim_check_source udpMem hM' hRows' hsimCur hlt hread hrm
          rw [hs6'] at hckSim; have hsockEq : sock' = sockSim := Library.ok_inj (hck.symm.trans hckSim)
          subst sock'; exact hsimNext
      · cases Library.ok_inj run; exact hsimCur
  exact hloopSim u.rows 0#usize out hloop hSimPre

end RealRfcAndSim

section NarrowSeamsAndChainLift

/-- Narrow transition seam for a one-way transport configuration call preserving
a layer invariant on the same boundary history. -/
def LayerSyncStep {S Q H : Type} (run : S → Q → Result S) (I : S → H → Prop) : Prop :=
  ∀ {s s' : S} {h : H} {req : Q}, I s h → run s req = ok s' → I s' h

abbrev TcpSyncStep {TM B G C O Q₃ X₃ : Type} (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (I₃ : fictionet_layer_tcp.Tcp TM B G C O → List (StackDriven.TcpEv Q₃ X₃) → Prop) : Prop :=
  LayerSyncStep (runTcpSyncCall tcpMem) I₃

abbrev UdpSyncStep {UM U P Rows Addr Q₄ X₄ : Type} (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (I₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List (StackDriven.UdpEv Q₄ X₄) → Prop) : Prop :=
  LayerSyncStep (runUdpSyncCall udpMem) I₄

variable {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rq Rq₀ Rq₁ Rq₂ Rd Rf Rf' Ur Ur₁ Ur₂ : Type}
variable {Q₁ A₁ Q₂ A₂ Q₃ X₃ Q₄ X₄ QSync₁ QSync₂ N KL KL₂ KA KB K KC : Type}

local notation "PairS" => layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂
local notation "ChainS" => layer.Chain L PairS (layer.Either Rq₁ Rq₂) Rq₀ N

/-- Lift a one-way pair configuration step through `PairInv` with unchanged merged pair history `H`. -/
theorem pair_socket_sync_step
    {num : layer.Routed Ab'} {runFirst : A₀ → QSync₁ → Result A₀} {runSecond : B₀ → QSync₂ → Result B₀}
    {I₃ : A₀ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {I₄ : B₀ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {pair pair' : PairS} {H} (inv : PairInv num I₃ I₄ pair H)
    (firstStep : LayerSyncStep runFirst I₃) (secondStep : LayerSyncStep runSecond I₄) (req : Sum QSync₁ QSync₂)
    (step : match req with
      | .inl q => ∃ a', runFirst pair.first q = ok a' ∧ pair' = { pair with first := a' }
      | .inr q => ∃ b', runSecond pair.second q = ok b' ∧ pair' = { pair with second := b' }) :
    PairInv num I₃ I₄ pair' H := by
  obtain ⟨h₃, h₄, i₃, i₄, merge⟩ := inv
  cases req with
  | inl q => obtain ⟨a', ha', rfl⟩ := step; exact ⟨h₃, h₄, firstStep i₃ ha', i₄, merge⟩
  | inr q => obtain ⟨b', hb', rfl⟩ := step; exact ⟨h₃, h₄, i₃, secondStep i₄ hb', merge⟩

/-- Lift a one-way pair configuration step through the outer `ChainInv` with
unchanged lower history and unchanged outer chain history. -/
theorem chain_outer_socket_sync_step
    {lo : layer.Takes L Bl Ab' Rf (layer.PairRefusal Ab' Rf') Rq₀ Rd N KL}
    {up : layer.Takes PairS Ab' (layer.Either Ab₁ Ab₂) (layer.PairRefusal Ab' Rf') (layer.Either Ur₁ Ur₂) (layer.Either Rq₁ Rq₂) Rq₀ N K}
    {num : layer.Routed Ab'} {runFirst : A₀ → QSync₁ → Result A₀} {runSecond : B₀ → QSync₂ → Result B₀}
    {lowerInv : L → List (Ev Bl Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rd Rf Q₂ A₂ N) → Prop}
    {I₃ : A₀ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop} {I₄ : B₀ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {state state' : ChainS} {history} (inv : ChainInv lo up lowerInv (PairInv num I₃ I₄) state history)
    (firstStep : LayerSyncStep runFirst I₃) (secondStep : LayerSyncStep runSecond I₄) (req : Sum QSync₁ QSync₂)
    (step : match req with
      | .inl q => ∃ a', runFirst state.upper.first q = ok a' ∧ state' = { state with upper := { state.upper with first := a' } }
      | .inr q => ∃ b', runSecond state.upper.second q = ok b' ∧ state' = { state with upper := { state.upper with second := b' } }) :
    ChainInv lo up lowerInv (PairInv num I₃ I₄) state' history := by
  obtain ⟨hLo, hUp, loInv, upInv, frame⟩ := inv
  cases req with
  | inl q => obtain ⟨a', ha', rfl⟩ := step
             exact ⟨hLo, hUp, loInv, pair_socket_sync_step (runFirst := runFirst) (runSecond := runSecond)
               upInv firstStep secondStep (.inl q : Sum QSync₁ QSync₂) ⟨a', ha', rfl⟩, frame⟩
  | inr q => obtain ⟨b', hb', rfl⟩ := step
             exact ⟨hLo, hUp, loInv, pair_socket_sync_step (runFirst := runFirst) (runSecond := runSecond)
               upInv firstStep secondStep (.inr q : Sum QSync₁ QSync₂) ⟨b', hb', rfl⟩, frame⟩

/-- Lift socket synchronization over any joined API whose calls preserve the layer histories. -/
theorem chain_socket_sync_reach_of
    {lo : layer.Takes L Bl Ab' Rf (layer.PairRefusal Ab' Rf') Rq₀ Rd N KL}
    {up : layer.Takes PairS Ab' (layer.Either Ab₁ Ab₂) (layer.PairRefusal Ab' Rf') (layer.Either Ur₁ Ur₂) (layer.Either Rq₁ Rq₂) Rq₀ N K}
    {chain : layer.Takes ChainS Bl (layer.Either Ab₁ Ab₂) Rf (layer.Either Ur₁ Ur₂) (layer.Either Rq₁ Rq₂) Rd N KC}
    {num : layer.Routed Ab'} {runFirst : A₀ → QSync₁ → Result A₀} {runSecond : B₀ → QSync₂ → Result B₀}
    {QB AB : Type} {baseApi : Api ChainS QB AB}
    {backUp : layer.Either Ur₁ Ur₂ → layer.Either Ab₁ Ab₂ → Prop}
    {sizedUp : layer.Either Rq₁ Rq₂ → Nat → Prop}
    {lowerInv : L → List (Ev Bl Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rd Rf Q₂ A₂ N) → Prop}
    {I₃ : A₀ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop} {I₄ : B₀ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    (baseStep : ∀ {before after}, Reach chain baseApi backUp before sizedUp after →
      ∀ {history}, ChainInv lo up lowerInv (PairInv num I₃ I₄) before history →
        ∃ nextHistory, ChainInv lo up lowerInv (PairInv num I₃ I₄) after nextHistory)
    (firstStep : LayerSyncStep runFirst I₃) (secondStep : LayerSyncStep runSecond I₄) {initial final : ChainS}
    (run : Reach chain (chainPairSyncApi runFirst runSecond baseApi) backUp initial sizedUp final)
    {history} (start : ChainInv lo up lowerInv (PairInv num I₃ I₄) initial history) :
    ∃ nextHistory, ChainInv lo up lowerInv (PairInv num I₃ I₄) final nextHistory := by
  let Inv := ChainInv lo up lowerInv (PairInv num I₃ I₄)
  refine run.oneCall (P := fun state => ∃ h, Inv state h) ⟨history, start⟩ ?_
  intro before after now _ witnessed step
  obtain ⟨h, inv⟩ := witnessed
  have keep (ordinary : Reach chain baseApi backUp before sizedUp after) : ∃ h', Inv after h' :=
    baseStep ordinary inv
  cases step with
  | @call _ request answer admitted returned =>
    cases request with
    | inl schedReq =>
      obtain ⟨⟨a, state⟩, hsched, hok⟩ := Library.bind_ok_inv returned; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      exact keep (.call (now := now) (q := schedReq) (x := a) .start admitted hsched)
    | inr syncReq =>
      cases syncReq with
      | inl q1 =>
        obtain ⟨a', ha', hok⟩ := Library.bind_ok_inv returned; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
        exact ⟨h, chain_outer_socket_sync_step (runFirst := runFirst) (runSecond := runSecond)
          inv firstStep secondStep (.inl q1 : Sum QSync₁ QSync₂) ⟨a', ha', rfl⟩⟩
      | inr q2 =>
        obtain ⟨b', hb', hok⟩ := Library.bind_ok_inv returned; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
        exact ⟨h, chain_outer_socket_sync_step (runFirst := runFirst) (runSecond := runSecond)
          inv firstStep secondStep (.inr q2 : Sum QSync₁ QSync₂) ⟨b', hb', rfl⟩⟩
  | arrive e neq => exact keep (.arrive .start e neq)
  | refused arrive backs refuse => exact keep (.refused .start arrive backs refuse)
  | release arrive release => exact keep (.release .start arrive release)
  | heldRefused arrive held backs refuse release => exact keep (.heldRefused .start arrive held backs refuse release)
  | pull e => exact keep (.pull .start e)
  | pulledRefused pull backs refuse => exact keep (.pulledRefused .start pull backs refuse)
  | want e => exact keep (.want .start e)
  | prepare e => exact keep (.prepare .start e)
  | emit prepare len emit => exact keep (.emit .start prepare len emit)
  | unsent prepare unsent => exact keep (.unsent .start prepare unsent)
  | deferred prepare defer => exact keep (.deferred .start prepare defer)
  | wrap header len sized wrap => exact keep (.wrap .start header len sized wrap)

/-- Standalone reach induction over `chainPairSyncApi runFirst runSecond (chainScheduleApi ...)`,
mirroring `Machines.Calls.chain_schedule_reach` without modifying `ChainIdle.lean`. -/
theorem chain_socket_sync_schedule_reach
    {lo : layer.Takes L Bl Ab' Rf (layer.PairRefusal Ab' Rf') Rq₀ Rd N KL}
    {up : layer.Takes PairS Ab' (layer.Either Ab₁ Ab₂) (layer.PairRefusal Ab' Rf') (layer.Either Ur₁ Ur₂) (layer.Either Rq₁ Rq₂) Rq₀ N K}
    {chain : layer.Takes ChainS Bl (layer.Either Ab₁ Ab₂) Rf (layer.Either Ur₁ Ur₂) (layer.Either Rq₁ Rq₂) Rd N KC}
    {num : layer.Routed Ab'} {runFirst : A₀ → QSync₁ → Result A₀} {runSecond : B₀ → QSync₂ → Result B₀}
    {baseApi : Api ChainS (layer.Either Q₃ Q₄) (layer.Either X₃ X₄)} {lowerApi : Api L Q₂ A₂}
    {upperApi : Api PairS (layer.Either Q₃ Q₄) (layer.Either X₃ X₄)} {lowerBound upperBound chainBound : Nat}
    {back : Rf → Bl → Prop} {backMid : layer.PairRefusal Ab' Rf' → Ab' → Prop} {backUp : layer.Either Ur₁ Ur₂ → layer.Either Ab₁ Ab₂ → Prop}
    {lowerInv : L → List (Ev Bl Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rd Rf Q₂ A₂ N) → Prop}
    {I₃ : A₀ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop} {I₄ : B₀ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sizedMid : Rq₀ → Nat → Prop} {sizedUp : layer.Either Rq₁ Rq₂ → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {lowerInside : L → U64 → Prop} {upperInside : PairS → U64 → Prop} {chainInside : ChainS → U64 → Prop} {upperArrival : Ab' → Prop}
    (lowerLaws : Lawful lo lowerApi lowerBound back backMid lowerInv sizedMid sizedDown (fun _ => True) lowerInside)
    (upperLaws : Lawful up upperApi upperBound backMid backUp (PairInv num I₃ I₄) sizedUp sizedMid (fun _ => True) upperInside upperArrival)
    (res : JoinResolution lo up lowerInv (PairInv num I₃ I₄) (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp (ChainInv lo up lowerInv (PairInv num I₃ I₄)) sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp (ChainInv lo up lowerInv (PairInv num I₃ I₄)))
    (firstStep : LayerSyncStep runFirst I₃) (secondStep : LayerSyncStep runSecond I₄) {initial final : ChainS}
    (run : Reach chain (chainPairSyncApi runFirst runSecond (chainScheduleApi lo up.LayerInst baseApi)) backUp initial sizedUp final)
    {history} (start : ChainInv lo up lowerInv (PairInv num I₃ I₄) initial history) :
    ∃ nextHistory, ChainInv lo up lowerInv (PairInv num I₃ I₄) final nextHistory :=
  chain_socket_sync_reach_of
    (fun step _ inv => chain_schedule_reach lowerLaws upperLaws res chainLaws answers step inv)
    firstStep secondStep run start

/-- Standalone counterpart of `ReachRecorded.iface_reach_joined_recorded` over
`chainPairSyncApi runFirst runSecond (chainScheduleApi ...)` under the narrow
`LayerSyncStep` seams (zero edits to `ChainIdle` or `ReachRecorded`). -/
theorem iface_reach_joined_recorded_with_socket_sync
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q₁ A₁} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'} {runFirst : A₀ → QSync₁ → Result A₀} {runSecond : B₀ → QSync₂ → Result B₀}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A₁ N) (Asked Rq Ur Q₁) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂) (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q₁ A₁ N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop} {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    {al₁ al₂ al₃ al₄ : Bool} {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ al₁) (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂)
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ al₃ ev₃) (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ al₄ ev₄)
    (hand : HandsOff (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)) (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h)) (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h)) (nh₁ : ∀ t now b t', l₁.arrive t now b ≠ ok (.Held, t'))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f) (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {ci : Q₂ → Bool} {ai : A₂ → Bool} {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₁ l₂ ti rix (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) bk₁ (pairBack bk₂) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons (chainT l₂ l₁ ti rix) (pairT num u₂ u₁) t rx
      (Unlessoned ci ai (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) (fun _ => True))
    (res : JoinResolution (chainT l₂ l₁ ti rix) (pairT num u₂ u₁)
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    (firstStep : LayerSyncStep runFirst (fun s h => ∃ l, Rel₃ s l h)) (secondStep : LayerSyncStep runSecond (fun s h => ∃ l, Rel₄ s l h))
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁ ti rix) t rx)
      (chainPairSyncApi runFirst runSecond (chainScheduleApi (chainT l₂ l₁ ti rix) (pairT num u₂ u₁).LayerInst (chainApi (pairApi a₃ a₄))))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧ Rel₄ s.upper.second g₄ h₄ ∧
      Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ci ai r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hC := chain_lawful joini.toHeldLessons insideRetry resi m₁.lawful m₁.answers m₂.lawful p₂.ofRel (by omega) (fun _ _ _ _ _ => trivial)
  have haC := chain_answers joini resi m₁.lawful m₁.answers m₂.lawful m₂.answers (fun _ _ _ _ _ => trivial)
  have hP := pair_lawful (num := num) m₃.lawful m₄.lawful fwd₃ fwd₄ total
  have haP := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have hc := chain_lawful join.toHeldLessons retries (res.unlessoned ci ai) hC.unlessoned haC.unlessoned hP (pair_padsNothing p₃.ofRel p₄.ofRel) hb hand.unlessoned
  have ha := chain_answers join (res.unlessoned ci ai) hC.unlessoned haC.unlessoned hP haP hand.unlessoned
  obtain ⟨_, -, H, ⟨hC', ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, eu, ea, eh₁, -, -⟩, rfl⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -, -, -, -, -, -⟩ :=
    chain_socket_sync_schedule_reach hC.unlessoned hP (res.unlessoned ci ai) hc ha firstStep secondStep run (history := [])
      ⟨[], [], ⟨[], ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, rfl⟩,
        ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, lk₁.records⟩, ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, ⟨?_, ?_⟩, mg⟩⟩
  have nl : losts hC' = [] := by
    rcases eh₁ with e | ⟨⟨t, n, b, t', e⟩, -⟩
    · exact e
    · exact absurd e (nh₁ t n b t')
  · rw [← lk.up, ups_unlesson, ups_unlesson, ← eu, outs_of_losts _ nl]
  · rw [← lk.down, aboves_unlesson, aboves_unlesson, ea]

end NarrowSeamsAndChainLift

#print axioms _root_.Machines.Calls.Reach.withSocketSyncCalls
#print axioms _root_.Machines.Calls.Reach.socketSync_to_pairSync
#print axioms udp_set_sources_reaches_joined
#print axioms udp_set_sizes_reaches_joined
#print axioms udp_check_sources_reaches_joined
#print axioms tcp_set_device_mtu_reaches_joined
#print axioms tcp_set_device_mtu_unchanged_eq
#print axioms tcp_set_device_mtu_same_keeps_rel
#print axioms udp_set_sources_same_keeps_rel
#print axioms udp_check_sources_keeps_rel
#print axioms udp_drop_unfit_zero_send_eq
#print axioms udp_set_sizes_zero_send_keeps_rel
#print axioms udp_zero_send_reconfig_sim
#print axioms pair_socket_sync_step
#print axioms chain_outer_socket_sync_step
#print axioms chain_socket_sync_reach_of
#print axioms chain_socket_sync_schedule_reach
#print axioms iface_reach_joined_recorded_with_socket_sync

end StackGlue.Poll

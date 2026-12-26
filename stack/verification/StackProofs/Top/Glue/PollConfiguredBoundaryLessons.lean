import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollIpPrepareIdleRing
import StackProofs.Lemmas.HeadlineInnerJoin
import StackProofs.Lemmas.HeadlineJoinCore
import StackProofs.Lemmas.HeadlineResolution
import StackProofs.Lemmas.IpLessons
import StackProofs.Lemmas.TcpQuiet
import IpLayer.Top.Join.Retries
import IpLayer.Top.Rfc.NoticeDone
import TcpLayer.Top.Join.ResolutionSettleMeets
import UdpLayer.Top.Join.ReportPullResolution
import LinkLayer.Top.Form.Ethernet.Meets

/-! # Evolved boundary lessons, retry operations, and resolutions

Proves all six composed boundary fields of `ParametricJoinedBundle` (`joini`,
`insideRetry`, `join`, `retries`, `resi`, and `res`) for arbitrary evolving
Link, IP, TCP, and UDP relations, reusing the relation-independent `JoinLessons`
and `JoinCalls` proofs wherever permitted and keeping every evolving witness
explicit. Also provides generic `Kept` preservation for silent resolution
events, native `icmp.Icmp.front`/`Ip.deferred_for` from `IpIcmpRingWf`,
relation-parametric UDP/TCP `LearnsQuiet`, minimal per-layer boundary
witnesses, and ready-to-plug concrete witnesses. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip fictionet_layer_tcp fictionet_layer_udp
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons StackTcpQuiet
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes networkTakes transportsTakes networkTold transportsLearns)

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-! ## Section 1: Generic `Kept` preservation for silent resolution events -/

section SilentResolutionKept

variable {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}
variable {r : Rfc E B U W D}
variable {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}

/-- Appending `Ev.resolving` preserves `Kept` with the exact same RFC log. -/
theorem kept_append_resolving {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (kept : Kept r rd l h) (token : Nat) : Kept r rd l (h ++ [.resolving token]) :=
  ⟨kept.allowed, by simpa [tookBelow_append, tookBelow] using kept.below,
    by simpa [tookAbove_append, tookAbove] using kept.above,
    by simpa using kept.up, by simpa using kept.down⟩

/-- Appending `Ev.failedUp` preserves `Kept` with the exact same RFC log. -/
theorem kept_append_failedUp {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (kept : Kept r rd l h) (token : Nat) : Kept r rd l (h ++ [.failedUp token]) :=
  ⟨kept.allowed, by simpa [tookBelow_append, tookBelow] using kept.below,
    by simpa [tookAbove_append, tookAbove] using kept.above,
    by simpa using kept.up, by simpa using kept.down⟩

/-- Appending `Ev.failed` preserves `Kept` whenever `rd.failed token = none`. -/
theorem kept_append_failed {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (kept : Kept r rd l h) (token : Nat) (silent : rd.failed token = none) :
    Kept r rd l (h ++ [.failed token]) :=
  ⟨kept.allowed, by simpa [tookBelow_append, tookBelow, silent] using kept.below,
    by simpa [tookAbove_append, tookAbove] using kept.above,
    by simpa using kept.up, by simpa using kept.down⟩

/-- Inserting `Ev.waiting` before a trailing `Ev.deferred` preserves `Kept` and
the exact deferral order whenever `rd.waiting token = none`. -/
theorem kept_insert_waiting_before_deferred {l : List E}
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : Nat}
    (kept : Kept r rd l (h ++ [.deferred now])) (token : Nat) (silent : rd.waiting token = none) :
    Kept r rd l (h ++ [.waiting token, .deferred now]) :=
  ⟨kept.allowed, by simpa [tookBelow_append, tookBelow, silent] using kept.below,
    by simpa [tookAbove_append, tookAbove] using kept.above,
    by simpa using kept.up, by simpa using kept.down⟩

end SilentResolutionKept

/-! ## Section 2: Native IP ring-wf `Icmp.front` and `Ip.deferred_for` effects -/

section IpRingDeferral

variable {R MB : Usize}

/-- `icmp.Icmp.front` succeeds on any `ipMem R MB` queue satisfying the compact
native ring invariant `IpIcmpRingWf` (no frozen `IpInv` needed). -/
theorem icmp_front_of_ringWf {q} (hWf : IpIcmpRingWf (R := R) (MB := MB) q) :
    ∃ o, icmp.Icmp.front (ipMem R MB) q = ok o := by
  by_cases hz : q.len = 0#usize
  · exact ⟨none, by unfold icmp.Icmp.front; simp [hz]⟩
  · have hPos : 0 < q.len.val := by
      have hNe : q.len.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
    obtain ⟨m, hm, hml⟩ := hWf.activeLen 0 hPos
    have hStartLt : q.start.val < q.queue.to_slice.length := by
      have h1 := hWf.startLt
      have h2 := hWf.countLe
      simpa [Slice.length, Array.to_slice] using (show q.start.val < 4 by omega)
    obtain ⟨m', hIdx, hEq⟩ := Library.ok_of_spec
      (Slice.index_usize_spec q.queue.to_slice q.start hStartLt)
    have hMod : (q.start.val + 0) % q.count.val = q.start.val := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hWf.startLt]
    rw [hMod] at hm
    have hSame : m' = m := by
      have hGet : q.queue.val[q.start.val]? = some m' := by
        have hEq' : q.queue.val[q.start.val]'(by simpa [Slice.length, Array.to_slice] using hStartLt) = m' := by
          simpa [Array.to_slice] using hEq.symm
        rw [List.getElem?_eq_getElem (by simpa [Slice.length, Array.to_slice] using hStartLt), hEq']
      exact Option.some.inj (hGet.symm.trans hm)
    subst hSame
    obtain ⟨hLenOk, _⟩ := IpLayerQueue.length_u32_ok m'.len (by have := hWf.sizeLe; omega)
    let hd0 : layer.Header (fictionet_interface_packets.Frame U32) :=
      { len := m'.len,
        requested := { next_hop := m'.hop, bytes := UScalar.cast .U32 m'.len, tos := 0#u8 },
        least := 0#usize }
    refine ⟨some hd0, ?_⟩
    unfold icmp.Icmp.front icmp.Icmp.first
    simp only [hz, ↓reduceIte]
    rw [show Array.Insts.CoreConvertAsRefSlice.as_ref q.queue = ok q.queue.to_slice from rfl,
      bind_ok, hIdx, bind_ok, hLenOk, bind_ok, bind_ok]

/-- Native `Ip.deferred_for` after `Ip.deferred` on any state whose ICMP ring
satisfies `IpIcmpRingWf`: updates only `u'.retry` when an ICMP frame is owed,
keeping `u'.deferred_at` and `u'.host` untouched. -/
theorem ip_deferred_for_of_ringWf {u u' : StackDriven.IpState R MB} {now : U64}
    (hDef : (ipTakes R MB).LayerInst.deferred u now = ok u')
    (hWf : IpIcmpRingWf u'.host.icmp) (retry : layer.Retry) :
    ∃ rOpt : Option (fictionet_core.addresses.Address × layer.Retry),
      (ipTakes R MB).LayerInst.deferred_for u now retry =
        ok { u' with deferred_at := u'.deferred_at, retry := rOpt } ∧
      (rOpt = u'.retry ∨ ∃ hop, rOpt = some (hop, retry)) := by
  obtain ⟨o, hFront⟩ := icmp_front_of_ringWf hWf
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (ipMem R MB) u now = ok u' at hDef
  change ∃ rOpt, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (ipMem R MB) u now retry = ok { u' with deferred_at := u'.deferred_at, retry := rOpt } ∧ _
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
  rw [hDef, bind_ok, hFront, bind_ok]
  cases o with
  | none => exact ⟨u'.retry, rfl, Or.inl rfl⟩
  | some unit => exact ⟨some (unit.requested.next_hop, retry), rfl, Or.inr ⟨unit.requested.next_hop, rfl⟩⟩

end IpRingDeferral

/-! ## Section 3: Relation-parametric transport quiet-lesson combinators -/

section TransportQuiet

variable {TM UM B G C O U P Rows Addr : Type}

/-- **UDP's Too Big lesson is quiet** for any evolving UDP relation preserved
by clearing `too_big` (analogous to `StackTcpQuiet.tcp_learns_quiet_of`). -/
theorem configured_udp_learns_quiet
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {H : Type} {I : fictionet_layer_udp.Udp UM U P Rows Addr → H → Prop}
    {valid : fictionet_interface_datagrams.TooBig → Prop}
    (keeps : ∀ {s h}, I s h → I { s with too_big := none } h)
    (good : ∀ {s h}, I s h → ∀ x, s.too_big = some x → valid x) :
    LearnsQuiet (StackHeadlineJoin.udpTakes udpMem) (UdpLayerTop.udpLearns udpMem) I valid
      (fun s => s.too_big) (fun s => { s with too_big := none }) where
  learned _ := rfl
  keeps := keeps
  valid_of := fun i e => good i _ e
  held _ := rfl
  held_refused _ _ := rfl
  release := fun {s _ _ r} e => by
    change ok s = ok r at e; obtain rfl := Result.ok_injective e; exact ⟨rfl, rfl⟩
  refused := fun {s _ _ r} e => by
    change ok s = ok r at e; obtain rfl := Result.ok_injective e; exact ⟨rfl, rfl⟩

/-- **Settled TCP's Too Big lesson is unconditionally quiet** for
`OpenResolutionRelWithSettle`, preserving the exact settle log and history. -/
theorem configured_tcp_settle_learns_quiet
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {laws : TcpLayerTopInv.TcpStorageLaws tcpMem}
    {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} :
    LearnsQuiet (StackHeadlineJoin.tcpTakes tcpMem) (TcpLayerTopJoin.tcpLearns tcpMem)
      (fun s h => ∃ l, TcpLayerTopJoin.OpenResolutionRelWithSettle tcpMem laws config key
        cookieKey deviceMtu s l h)
      (fun _ => True)
      (fun s => s.too_big) (fun s => { s with too_big := none }) :=
  tcp_learns_quiet_of (fun ⟨l, rel⟩ => ⟨l, rel.with_too_big none⟩) (fun _ _ _ => trivial)

/-- **The TCP/UDP transport pair's Too Big lesson is quiet** for any evolving
TCP and UDP relations preserved by clearing `too_big`. -/
theorem configured_transports_learns_quiet
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {E₃ Q₃ A₃ E₄ Q₄ A₄ : Type}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
    (keepsTcp : ∀ {s l h}, Rel₃ s l h → Rel₃ { s with too_big := none } l h)
    (keepsUdp : ∀ {s l h}, Rel₄ s l h → Rel₄ { s with too_big := none } l h) :
    LearnsQuiet (transportsTakes tcpMem udpMem) (transportsLearns tcpMem udpMem)
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (fun _ => True)
      (pairLesson (fun s => s.too_big) (fun s => s.too_big))
      (pairMove (fun s => s.too_big) (fun s => { s with too_big := none })
        (fun s => { s with too_big := none })) :=
  LearnsQuiet.pair
    (tcp_learns_quiet_of (fun ⟨l, rel⟩ => ⟨l, keepsTcp rel⟩) (fun _ _ _ => trivial))
    (configured_udp_learns_quiet udpMem (fun ⟨l, rel⟩ => ⟨l, keepsUdp rel⟩) (fun _ _ _ => trivial))

end TransportQuiet

/-! ## Section 4: Minimal per-layer boundary witnesses -/

section BoundaryWitnesses

/-- Minimal Link boundary witness: reading an incomplete IPv6 resolution
records the token with the Link state and RFC log unchanged. -/
structure LinkBoundaryWitness {E₁ : Type}
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop) : Prop where
  resolving : ∀ {s l h} (rq : fictionet_interface_packets.Frame U32), Rel₁ s l h →
    ∃ token, linkTakes.LayerInst.resolving_v6 s rq = ok (token, s) ∧
      Rel₁ s l (h ++ token.toList.map fun t => Ev.resolving t.val)

/-- Build `LinkBoundaryWitness` from a history-extension proof for
`Ev.resolving`, using native `LinkEffect.resolving_v6_read`. -/
theorem LinkBoundaryWitness.of_recordResolving {E₁ : Type}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    (record : ∀ {s l h} (t : U128), Rel₁ s l h → Rel₁ s l (h ++ [.resolving t.val])) :
    LinkBoundaryWitness Rel₁ where
  resolving := by
    intro s l h rq rel
    obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s rq
    refine ⟨token, run, ?_⟩
    cases token with
    | none => simpa using rel
    | some t => exact record t rel

/-- Minimal IP boundary witness for `insideRetry`, `resi`, and `res`, keeping
the IP RFC log unchanged across retry, failure-slot, and waiting callbacks. -/
structure IpBoundaryWitness (R MB : Usize) {E₂ : Type}
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop) : Prop where
  deferredFor : ∀ {u u' l h now} (retry : layer.Retry),
    (ipTakes R MB).LayerInst.deferred u now = ok u' → Rel₂ u' l h →
    ∃ v, (ipTakes R MB).LayerInst.deferred_for u now retry = ok v ∧ Rel₂ v l h
  lowerProgress : ∀ {u l h}, Rel₂ u l h →
    ∃ v, (ipTakes R MB).LayerInst.lower_progress u = ok v ∧ Rel₂ v l h
  takeFailedV6 : ∀ {u l h}, Rel₂ u l h →
    ∃ o u', (ipTakes R MB).LayerInst.take_failed_v6 u = ok (o, u') ∧
      Rel₂ u' l (h ++ o.toList.map fun t => Ev.failedUp t.val)
  recordFailed : ∀ {u l h} (t : U128), Rel₂ u l h → Rel₂ u l (h ++ [.failed t.val])
  recordWaiting : ∀ {u l h now} (t : U128),
    Rel₂ u l (h ++ [.deferred (callTime now)]) →
    Rel₂ u l (h ++ [.waiting t.val, .deferred (callTime now)])

/-- Build `IpBoundaryWitness` for any evolved IP relation from `IpIcmpRingWf`
and field-level invariance under `deferred_at`/`retry` and clearing `failed_v6`. -/
theorem IpBoundaryWitness.of_ringWf_and_fields {R MB : Usize} {E₂ : Type}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    (ringWf : ∀ {u l h}, Rel₂ u l h → IpIcmpRingWf u.host.icmp)
    (keepsRetry : ∀ {u l h} (d : U64)
      (r : Option (fictionet_core.addresses.Address × layer.Retry)),
      Rel₂ u l h → Rel₂ { u with deferred_at := d, retry := r } l h)
    (keepsClearFailedV6 : ∀ {u l h}, Rel₂ u l h →
      Rel₂ { u with failed_v6 := 0#u128 } l
        (h ++ (if u.failed_v6 = 0#u128 then none else some u.failed_v6).toList.map
          fun t => Ev.failedUp t.val))
    (recordFailed : ∀ {u l h} (t : U128), Rel₂ u l h → Rel₂ u l (h ++ [.failed t.val]))
    (recordWaiting : ∀ {u l h now} (t : U128),
      Rel₂ u l (h ++ [.deferred (callTime now)]) →
      Rel₂ u l (h ++ [.waiting t.val, .deferred (callTime now)])) :
    IpBoundaryWitness R MB Rel₂ where
  deferredFor retry hDef rel := by
    obtain ⟨rOpt, hRun, _⟩ := ip_deferred_for_of_ringWf hDef (ringWf rel) retry
    exact ⟨_, hRun, keepsRetry _ rOpt rel⟩
  lowerProgress := by
    intro u _ _ rel
    obtain ⟨v, run⟩ := IpLayerTop.lower_progress_returns (ipMem R MB) u
    refine ⟨v, run, ?_⟩
    rw [IpLayerTop.lower_progress_shape (ipMem R MB) run]
    exact keepsRetry _ _ rel
  takeFailedV6 rel :=
    ⟨_, _, IpEffect.ip_take_failed_v6_effect (ipMem R MB) _, keepsClearFailedV6 rel⟩
  recordFailed := recordFailed
  recordWaiting := recordWaiting

/-- Minimal TCP boundary witness for `join` and `res`. -/
structure TcpBoundaryWitness {TM B G C O E₃ Q₃ A₃ : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop) : Prop where
  keepsTooBig : ∀ {s l h}, Rel₃ s l h → Rel₃ { s with too_big := none } l h
  failedV6 : ∀ {s h} (now : U64) (token : U128), token ≠ 0#u128 → (∃ l, Rel₃ s l h) →
    ∃ next, (StackHeadlineJoin.tcpTakes tcpMem).LayerInst.failed_v6 s now token = ok next ∧
      ∃ l, Rel₃ next l (h ++ [.failed token.val])
  waitingV6 : ∀ {s₀ s h₀ h now hd} (token : U128), token ≠ 0#u128 →
    (∃ l, Rel₃ s₀ l h₀) →
    (StackHeadlineJoin.tcpTakes tcpMem).LayerInst.prepare s₀ now = ok (some hd, s) →
    (∃ l, Rel₃ s l h) →
    ∃ marked next, (StackHeadlineJoin.tcpTakes tcpMem).LayerInst.waiting_for_v6 s token = ok marked ∧
      (StackHeadlineJoin.tcpTakes tcpMem).LayerInst.deferred marked now = ok next ∧
      ∃ l, Rel₃ next l (h ++ [.waiting token.val, .deferred (callTime now)])

/-- Minimal UDP boundary witness for `join` and `res`. -/
structure UdpBoundaryWitness {UM U P Rows Addr E₄ Q₄ A₄ : Type}
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop) : Prop where
  keepsTooBig : ∀ {u l h}, Rel₄ u l h → Rel₄ { u with too_big := none } l h
  failedV6 : ∀ {u h} (now : U64) (token : U128), token ≠ 0#u128 → (∃ l, Rel₄ u l h) →
    ∃ u', (StackHeadlineJoin.udpTakes udpMem).LayerInst.failed_v6 u now token = ok u' ∧
      ∃ l, Rel₄ u' l (h ++ [.failed token.val])
  waitingV6 : ∀ {u₀ u h₀ h now hd} (token : U128), token ≠ 0#u128 →
    (∃ l, Rel₄ u₀ l h₀) →
    (StackHeadlineJoin.udpTakes udpMem).LayerInst.prepare u₀ now = ok (some hd, u) →
    (∃ addr, hd.requested.destination = .V6 addr) →
    (∃ l, Rel₄ u l h) →
    ∃ marked next, (StackHeadlineJoin.udpTakes udpMem).LayerInst.waiting_for_v6 u token = ok marked ∧
      (StackHeadlineJoin.udpTakes udpMem).LayerInst.deferred marked now = ok next ∧
      ∃ l, Rel₄ next l (h ++ [.waiting token.val, .deferred (callTime now)])

end BoundaryWitnesses

/-! ## Section 5: All six `ParametricJoinedBundle` boundary fields -/

/-- All six composed boundary fields of `ParametricJoinedBundle` (`joini`,
`insideRetry`, `join`, `retries`, `resi`, `res`), parametric over evolving
four-layer relations and time predicate `okT`. -/
structure ConfiguredBoundaryLaws
    (R MB : Usize) {TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {E₁ E₂ E₃ Q₃ A₃ E₄ Q₄ A₄ : Type}
    (bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop)
    (bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop)
    (Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop)
    (okT : U64 → Prop := fun _ => True) : Prop where
  joini : JoinLessons linkTakes (ipTakes R MB)
    StackHeadlineJoin.linkTold (StackHeadlineJoin.ipLearns (ipMem R MB))
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
    bk₁ (pairBack bk₂) okT (fun _ => False)
  insideRetry : joini.Operations
  join : JoinLessons (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (networkTold R MB)
    (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
    (pairBack bk₂) (pairBackUp (fun _ _ => True) (fun _ _ => True))
    okT (fun _ => True)
  retries : join.Operations
  resi : JoinResolution linkTakes (ipTakes R MB)
    (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) okT
  res : JoinResolution (networkTakes R MB)
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
    (ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) okT

section ComposedBoundary

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ E₂ B₂ U₂ W₂ D₂ E₃ Q₃ A₃ E₄ Q₄ A₄ : Type}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {okT : U64 → Prop}

/-- Field 1 (`ParametricJoinedBundle.joini`): reuses `link_ip_lessons`. -/
theorem configured_joini :
    JoinLessons linkTakes (ipTakes R MB)
      StackHeadlineJoin.linkTold (StackHeadlineJoin.ipLearns (ipMem R MB))
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      bk₁ (pairBack bk₂) okT (fun _ => False) :=
  link_ip_lessons (ipMem R MB)

/-- Field 2 (`ParametricJoinedBundle.insideRetry`): `link_want_retry` + IP witness. -/
theorem configured_insideRetry (ipW : IpBoundaryWitness R MB Rel₂) :
    JoinCalls linkTakes.LayerInst (ipTakes R MB).LayerInst (fun s h => ∃ l, Rel₂ s l h) where
  want := link_want_retry
  defer hDef := fun ⟨l, rel⟩ retry =>
    let ⟨v, hRun, rel'⟩ := ipW.deferredFor retry hDef rel
    ⟨v, hRun, l, rel'⟩
  progress := fun ⟨l, rel⟩ =>
    let ⟨v, hRun, rel'⟩ := ipW.lowerProgress rel
    ⟨v, hRun, l, rel'⟩

/-- Field 3 (`ParametricJoinedBundle.join`): reuses `link_ip_lessons_below`,
`ip_told_rec`, and paired quiet transport lessons. -/
theorem configured_join
    (m₂ : MeetsRfc (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) r₂ rd₂ b₂
      bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂)
    (tcpW : TcpBoundaryWitness tcp.fictionet_layer_tcpmemoryMemoryInst Rel₃)
    (udpW : UdpBoundaryWitness udp.fictionet_layer_udpmemoryMemoryInst Rel₄) :
    JoinLessons (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      (networkTold R MB)
      (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB)
          (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp (fun _ _ => True) (fun _ _ => True))
      okT (fun _ => True) :=
  link_ip_lessons_below (ipMem R MB) (okT := okT) (valid := fun _ => True)
    (I₁ := fun s h => ∃ l, Rel₁ s l h) (I := fun s h => ∃ l, Rel₂ s l h)
    (configured_transports_learns_quiet
      tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst
      tcpW.keepsTooBig udpW.keepsTooBig)
    (ip_told_rec (okT := okT) (valid := fun _ => True) m₂)

/-- Field 4 (`ParametricJoinedBundle.retries`): reuses `linkIp_transports_calls`. -/
theorem configured_retries :
    JoinCalls (networkTakes R MB).LayerInst
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) :=
  linkIp_transports_calls (ipMem R MB)
    tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

/-- Field 5 (`ParametricJoinedBundle.resi`): inner Link-IP `JoinResolution`. -/
theorem configured_resi (linkW : LinkBoundaryWitness Rel₁) (ipW : IpBoundaryWitness R MB Rel₂) :
    JoinResolution linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) okT where
  takeFailed rel := ⟨none, _, rfl, by simpa using rel⟩
  failed token _ _ _ := fun ⟨l, rel⟩ => ⟨_, rfl, l, ipW.recordFailed token rel⟩
  resolving rq := fun ⟨l, rel⟩ =>
    let ⟨token, read, after⟩ := linkW.resolving rq rel
    ⟨token, _, read, l, after⟩
  waiting token _ _ _ deferred := fun ⟨l, rel⟩ _ _ _ =>
    ⟨_, _, rfl, deferred, l, ipW.recordWaiting token rel⟩

/-- Parametric `Chain.take_failed_v6` on the evolving Link-IP chain. -/
theorem configured_network_take_failed (ipW : IpBoundaryWitness R MB Rel₂)
    {s : Network R MB} {H}
    (related : ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) s H) :
    ∃ token next, (networkTakes R MB).LayerInst.take_failed_v6 s = ok (token, next) ∧
      ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) next
        (H ++ token.toList.map fun t => Ev.failedUp t.val) :=
  chain_take_failed (tells := StackHeadlineJoin.linkTold)
    (learns := StackHeadlineJoin.ipLearns (ipMem R MB))
    (fun ⟨l, rel⟩ =>
      let ⟨token, next, took, after⟩ := ipW.takeFailedV6 rel
      ⟨token, next, took, l, after⟩)
    related

/-- Parametric `Chain.resolving_v6` on the evolving Link-IP chain. -/
theorem configured_network_resolving
    (m₂ : MeetsRfc (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) r₂ rd₂ b₂
      bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂)
    (linkW : LinkBoundaryWitness Rel₁)
    {s : Network R MB} {H} (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (related : ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) s H) :
    ∃ token next, (networkTakes R MB).LayerInst.resolving_v6 s rq = ok (token, next) ∧
      ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) next
        (H ++ token.toList.map fun t => Ev.resolving t.val) :=
  chain_resolving (tells := StackHeadlineJoin.linkTold)
    (learns := StackHeadlineJoin.ipLearns (ipMem R MB))
    m₂.lawful
    (fun rq ⟨l, rel⟩ =>
      let ⟨token, read, after⟩ := linkW.resolving rq rel
      ⟨token, _, read, l, after⟩)
    (fun {ip _} _ rel => ⟨none, ip, rfl, by simpa using rel⟩)
    rq related

/-- Field 6 (`ParametricJoinedBundle.res`): outer Network-Transports
`JoinResolution` via `JoinResolution.pairUpperResolving` and native token
readbacks (`link_ip_failed_token`, `link_ip_resolution_token`). -/
theorem configured_res
    (m₂ : MeetsRfc (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) r₂ rd₂ b₂
      bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂)
    (linkW : LinkBoundaryWitness Rel₁)
    (ipW : IpBoundaryWitness R MB Rel₂)
    (tcpW : TcpBoundaryWitness tcp.fictionet_layer_tcpmemoryMemoryInst Rel₃)
    (udpW : UdpBoundaryWitness udp.fictionet_layer_udpmemoryMemoryInst Rel₄) :
    JoinResolution (networkTakes R MB)
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst)
      (ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) okT := by
  apply JoinResolution.pairUpperResolving
  · intro _ _ related; exact configured_network_take_failed ipW related
  · intro _ _ rq related; exact configured_network_resolving m₂ linkW rq related
  · intro _ _ _ _ _ now token _ took _ related
    exact tcpW.failedV6 now token
      (link_ip_failed_token (ipMem R MB) StackHeadlineJoin.linkTold
        (StackHeadlineJoin.ipLearns (ipMem R MB)) took).2 related
  · intro _ _ _ _ _ now token _ took _ related
    exact udpW.failedV6 now token
      (link_ip_failed_token (ipMem R MB) StackHeadlineJoin.linkTold
        (StackHeadlineJoin.ipLearns (ipMem R MB)) took).2 related
  · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepared ready _
    exact tcpW.waitingV6 token
      (link_ip_resolution_token (ipMem R MB) StackHeadlineJoin.linkTold
        (StackHeadlineJoin.ipLearns (ipMem R MB)) hd.requested receipt).1 before prepared ready
  · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepared ready _
    have ⟨nonzero, ipv6⟩ := link_ip_resolution_token (ipMem R MB) StackHeadlineJoin.linkTold
      (StackHeadlineJoin.ipLearns (ipMem R MB)) hd.requested receipt
    exact udpW.waitingV6 token nonzero before prepared ipv6 ready

/-- Combined 6-field boundary law package (`joini`, `insideRetry`, `join`,
`retries`, `resi`, `res`) for arbitrary evolving four-layer relations. -/
theorem configured_boundary_laws
    (m₂ : MeetsRfc (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) r₂ rd₂ b₂
      bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂)
    (linkW : LinkBoundaryWitness Rel₁) (ipW : IpBoundaryWitness R MB Rel₂)
    (tcpW : TcpBoundaryWitness tcp.fictionet_layer_tcpmemoryMemoryInst Rel₃)
    (udpW : UdpBoundaryWitness udp.fictionet_layer_udpmemoryMemoryInst Rel₄) :
    ConfiguredBoundaryLaws R MB tcp udp bk₁ bk₂ Rel₁ Rel₂ Rel₃ Rel₄ okT where
  joini := configured_joini
  insideRetry := configured_insideRetry ipW
  join := configured_join m₂ tcpW udpW
  retries := configured_retries
  resi := configured_resi linkW ipW
  res := configured_res m₂ linkW ipW tcpW udpW

end ComposedBoundary

/-! ## Section 6: Concrete witnesses and end-to-end compile check -/

section ConcreteWitnesses

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- Concrete `LinkBoundaryWitness` for `LinkConfigRel c₀`. -/
theorem linkBoundaryWitness_config (c₀ : _root_.Link.Calls.Config) :
    LinkBoundaryWitness (Unlimited (LinkConfigRel c₀)) where
  resolving rq rel :=
    let ⟨token, ran, after⟩ := linkConfigRel_resolving_v6 rel.1 rq
    ⟨token, ran, after, rel.2⟩

/-- Concrete `LinkBoundaryWitness` for static Link relations (`TopRel`,
`DisabledV6EthRel`, or `BareIpRel`). -/
theorem linkBoundaryWitness_static
    {Rel₁ : StackDriven.LinkState → List _root_.Link.Calls.Ev → List PollLinkEv → Prop}
    (shape : (∃ c, Rel₁ = Unlimited (LinkLayerTop.TopRel c)) ∨
      (∃ c, Rel₁ = Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c)) ∨
      (∃ c, Rel₁ = Unlimited (LinkLayerBareIp.BareIpRel c))) :
    LinkBoundaryWitness Rel₁ where
  resolving rq rel := LinkLayerTop.link_rel_resolving shape rel rq

/-- Concrete `IpBoundaryWitness` for static `IpLayerTop.IpRelHosts`. -/
theorem ipBoundaryWitness_static
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts) (ipConfig : fictionet_layer_ip.Config)
    (addresses4 : List fictionet_layer_ip.Cidr4) (groups4 : List U32) (groups6 : List U128)
    (initial : FictionetSpec.Ip.Host.Whole.State → Prop) :
    IpBoundaryWitness R MB
      (IpLayerTop.IpRelHosts (ipMem R MB) hosts ipConfig addresses4 groups4 groups6 initial) where
  deferredFor retry hDef rel := IpLayerTop.ipRelHosts_deferred_for hDef rel retry
  lowerProgress rel := IpLayerTop.ipRelHosts_lower_progress rel
  takeFailedV6 rel := rel.take_failed_v6
  recordFailed t rel := rel.record_failed t.val
  recordWaiting t rel := rel.record_waiting t.val

/-- Unconditional `TcpBoundaryWitness` for settled TCP (`OpenResolutionRelWithSettle`). -/
theorem tcpBoundaryWitness_open_settle
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (laws : TcpLayerTopInv.TcpStorageLaws tcpMem) (config : fictionet_layer_tcp.memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) :
    TcpBoundaryWitness tcpMem
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcpMem laws config key cookieKey deviceMtu) where
  keepsTooBig rel := rel.with_too_big none
  failedV6 now token nonzero rel :=
    let ⟨_, rel⟩ := rel
    let ⟨next, _, run, after, _⟩ :=
      TcpLayerTopJoin.tcp_resolution_failed_with_settle now token nonzero rel
    ⟨next, run, _, after⟩
  waitingV6 token nonzero before prepared ready :=
    let ⟨_, ready⟩ := ready
    let ⟨marked, next, _, waited, deferred, after, _⟩ :=
      TcpLayerTopJoin.tcp_resolution_waiting_with_settle TcpLayerTopJoin.tcp_prepare_keeps
        token nonzero before prepared ready
    ⟨marked, next, waited, deferred, _, after⟩

/-- Concrete `UdpBoundaryWitness` for `UdpReportPullRel`. -/
theorem udpBoundaryWitness_report_pull
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (metaLaw : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rowsLaw : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (c : UdpLayerSim.Cfg) (facts : Udp.Host.Facts) (n : Usize) :
    UdpBoundaryWitness udpMem (UdpLayerTop.UdpReportPullRel udpMem c facts n) where
  keepsTooBig rel := by
    obtain ⟨kept, q, tagged, related, stable⟩ := rel
    refine ⟨kept, q, tagged, { related with sim := ?_ }, stable⟩
    cases related.sim; constructor <;> assumption
  failedV6 now token _ rel := by
    obtain ⟨agree, write, past, noneBack⟩ := rowsLaw
    exact UdpLayerTop.udp_report_pull_failed
      ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩ now token rel
  waitingV6 token _ before prepared ipv6 ready := by
    obtain ⟨agree, write, past, noneBack⟩ := rowsLaw
    exact UdpLayerTop.udp_report_pull_waiting (UdpLayerRfc.Lawful.of_chain metaLaw)
      ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩ token before prepared ipv6 ready

section OpenSettleSpecializations

variable {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
variable {tcpCfg : fictionet_layer_tcp.memory.Config}
variable {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- Specialize `configured_boundary_laws` to settled TCP (`OpenResolutionRelWithSettle`). -/
theorem configured_boundary_laws_open_settle
    {E₁ E₂ B₂ U₂ W₂ D₂ E₄ Q₄ A₄ : Type}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
    {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
    {okT : U64 → Prop}
    (m₂ : MeetsRfc (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) r₂ rd₂ b₂
      bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂)
    (linkW : LinkBoundaryWitness Rel₁) (ipW : IpBoundaryWitness R MB Rel₂)
    (udpW : UdpBoundaryWitness udp.fictionet_layer_udpmemoryMemoryInst Rel₄) :
    ConfiguredBoundaryLaws R MB tcp udp bk₁ bk₂ Rel₁ Rel₂
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        laws tcpCfg tcpKey cookieKey deviceMtu) Rel₄ okT :=
  configured_boundary_laws m₂ linkW ipW
    (tcpBoundaryWitness_open_settle tcp.fictionet_layer_tcpmemoryMemoryInst
      laws tcpCfg tcpKey cookieKey deviceMtu) udpW

/-- End-to-end instantiation of all six boundary fields on `LinkConfigRel c₀`
with `IpRelHosts`, `OpenResolutionRelWithSettle`, and `UdpReportPullRel`. -/
theorem configured_eth_v6_boundary_laws_of_static_ip_udp
    {c₀ : _root_.Link.Calls.Config} {hosts : FictionetSpec.Ip.Host.Whole.Hosts}
    {ipConfig : fictionet_layer_ip.Config} {addresses4 : List fictionet_layer_ip.Cidr4}
    {groups4 : List U32} {groups6 : List U128} {initial : FictionetSpec.Ip.Host.Whole.State → Prop}
    {r₂ : Rfc FictionetSpec.Ip.Host.Whole.Ev FictionetSpec.Ip.Host.Whole.Below
      FictionetSpec.Ip.Host.Whole.Up FictionetSpec.Ip.Host.Whole.FromTransport
      FictionetSpec.Ip.Host.Whole.Down}
    (udpMeta : Machines.Storage.SliceLawful
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (udpRows : Machines.Storage.RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {udpC : UdpLayerSim.Cfg} {udpFacts : Udp.Host.Facts} {udpN : Usize}
    (m₂ : MeetsRfc (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) r₂
      RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack)
      (IpLayerTop.IpRelHosts (ipMem R MB) hosts ipConfig addresses4 groups4 groups6 initial)
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true none) :
    ConfiguredBoundaryLaws R MB tcp udp RfcFormIpReading.ipBack TcpProtoSpec.HostCalls.tcpBack
      (Unlimited (LinkConfigRel c₀))
      (IpLayerTop.IpRelHosts (ipMem R MB) hosts ipConfig addresses4 groups4 groups6 initial)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        laws tcpCfg tcpKey cookieKey deviceMtu)
      (UdpLayerTop.UdpReportPullRel udp.fictionet_layer_udpmemoryMemoryInst udpC udpFacts udpN)
      (fun _ => True) :=
  configured_boundary_laws_open_settle m₂ (linkBoundaryWitness_config c₀)
    (ipBoundaryWitness_static hosts ipConfig addresses4 groups4 groups6 initial)
    (udpBoundaryWitness_report_pull udp.fictionet_layer_udpmemoryMemoryInst
      udpMeta udpRows udpC udpFacts udpN)

end OpenSettleSpecializations

end ConcreteWitnesses

#print axioms kept_append_resolving
#print axioms kept_append_failedUp
#print axioms kept_append_failed
#print axioms kept_insert_waiting_before_deferred
#print axioms icmp_front_of_ringWf
#print axioms ip_deferred_for_of_ringWf
#print axioms configured_udp_learns_quiet
#print axioms configured_tcp_settle_learns_quiet
#print axioms configured_transports_learns_quiet
#print axioms LinkBoundaryWitness.of_recordResolving
#print axioms IpBoundaryWitness.of_ringWf_and_fields
#print axioms configured_joini
#print axioms configured_insideRetry
#print axioms configured_join
#print axioms configured_retries
#print axioms configured_resi
#print axioms configured_network_take_failed
#print axioms configured_network_resolving
#print axioms configured_res
#print axioms configured_boundary_laws
#print axioms linkBoundaryWitness_config
#print axioms linkBoundaryWitness_static
#print axioms ipBoundaryWitness_static
#print axioms tcpBoundaryWitness_open_settle
#print axioms udpBoundaryWitness_report_pull
#print axioms configured_boundary_laws_open_settle
#print axioms configured_eth_v6_boundary_laws_of_static_ip_udp

end StackGlue.Poll

import StackProofs.Top.Glue.PollCursorFreshBundle

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer networkTakes networkTold transportsTakes transportsLearns)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "BundleAt" => fun (guard : Option (StackDriven.IpState R MB → Prop)) =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
  r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
  r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial guard

variable {headerGuard : Option (StackDriven.IpState R MB → Prop)}

local notation "FreshBundle" => BundleAt (some (fun s => Last6Fresh (liveRoutes6 s) s))

private theorem ip_deferred_preserves_host {s next : StackDriven.IpState R MB} {tick : U64}
    (ran : (ipLayer R MB).deferred s tick = ok next) : next.host = s.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (ipMem R MB) s tick = ok next at ran
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran <;> (cases Library.ok_inj ran; rfl)

private theorem chainInv_ipFresh_to_base {T : U64} {s : Network R MB} {H}
    (inv : ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T) s H) :
    ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) s H ∧
      IpEgressClockReadyAt T s.upper := by
  obtain ⟨h₁, h₂, hL, ⟨hI, hclk⟩, hRest⟩ := inv
  exact ⟨⟨h₁, h₂, hL, hI, hRest⟩, hclk⟩

private theorem chainInv_ipFresh_of_base {T : U64} {s : Network R MB} {H}
    (inv : ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h) s H)
    (hclk : IpEgressClockReadyAt T s.upper) :
    ChainInv linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T) s H := by
  obtain ⟨h₁, h₂, hL, hI, hRest⟩ := inv
  exact ⟨h₁, h₂, hL, ⟨hI, hclk⟩, hRest⟩

private theorem heldOn_network_ipFresh_to_base {T : U64} {s : Network R MB} {h} {now : U64}
    (held : HeldOn (networkTakes R MB) (pairBack bk₂)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T)))
      s h now) :
    HeldOn (networkTakes R MB) (pairBack bk₂)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      s h now ∧ IpEgressClockReadyAt T s.upper := by
  have toBase : ∀ {t k}, Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T)) t k →
      Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)) t k :=
    fun ⟨hC, hc, heq⟩ => ⟨hC, (chainInv_ipFresh_to_base hc).1, heq⟩
  have hClk : IpEgressClockReadyAt T s.upper := by
    obtain ⟨s', hrel, ⟨_, hc, _⟩⟩ := held.drop
    obtain ⟨u', hu', rfl⟩ := network_release_eq hrel
    have hr := IpLayerTop.release_host (ipMem R MB) s.upper s.upper.host now none (fun _ _ => by simp)
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release (ipMem R MB) s.upper now none = ok u' at hu'
    rw [hu', bind_ok] at hr
    have hHost : u'.host = s.upper.host := by simpa using congrArg Ip.host (Library.ok_inj hr)
    have hle := (chainInv_ipFresh_to_base hc).2
    exact hle.of_same_host hHost.symm
  refine ⟨⟨?_, ?_⟩, hClk⟩
  · obtain ⟨s', er, hi⟩ := held.drop; exact ⟨s', er, toBase hi⟩
  · obtain ⟨o, eo, ko⟩ := held.held
    refine ⟨o, eo, fun x hx => ?_⟩
    obtain ⟨⟨s', er, hi⟩, kr⟩ := ko x hx
    exact ⟨⟨s', er, toBase hi⟩, fun why hw =>
      let ⟨k', ek, s'', er', hi'⟩ := kr why hw; ⟨k', ek, s'', er', toBase hi'⟩⟩

/-- Inner Link-IP `JoinCalls` at the reached IP clock. -/
theorem AdmittedClockJoinedBundle.innerJoinCallsAtFresh (bundle : BundleAt headerGuard) (T : U64) :
    JoinCalls linkTakes.LayerInst (ipTakes R MB).LayerInst (IpRelAtFreshClock Rel₂ T) where
  want := bundle.insideRetry.want
  defer := fun hDef ⟨rel, hclk⟩ retry =>
    let ⟨v, hrun, rel'⟩ := bundle.insideRetry.defer hDef rel retry
    ⟨v, hrun, rel', by
      have sameHost := ip_deferred_preserves_host hDef
      exact (hclk.of_same_host sameHost.symm).of_deferred_for hrun⟩
  progress := fun ⟨rel, hclk⟩ =>
    let ⟨v, hrun, rel'⟩ := bundle.insideRetry.progress rel
    ⟨v, hrun, rel', hclk.of_lower_progress hrun⟩

/-- Inner Link-IP `JoinResolution` at the reached IP clock and `okT := fun now => now = T`. -/
theorem AdmittedClockJoinedBundle.innerResAtFresh (bundle : BundleAt headerGuard) (T : U64) :
    JoinResolution linkTakes (ipTakes R MB)
      (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T) (fun now => now = T) where
  takeFailed := bundle.resi.takeFailed
  failed := fun token h1 h2 _ ⟨rel, hclk⟩ =>
    let ⟨u', hrun, rel'⟩ := bundle.resi.failed token h1 h2 trivial rel
    ⟨u', hrun, rel', by
      change ok _ = ok u' at hrun; cases Library.ok_inj hrun; exact hclk⟩
  resolving := bundle.resi.resolving
  waiting := fun token h1 h2 hDef ⟨rel', hclk'⟩ ⟨rel0, _⟩ hPrep ⟨rel, _⟩ =>
    let ⟨w, d, hWait, hDefW, relD⟩ := bundle.resi.waiting token h1 h2 hDef rel' rel0 hPrep rel
    ⟨w, d, hWait, hDefW, relD, by
      change ok _ = ok w at hWait; cases Library.ok_inj hWait
      exact hclk'.of_same_host
        ((ip_deferred_preserves_host hDefW).trans (ip_deferred_preserves_host hDef).symm)⟩

/-- Outer Network-Transports `JoinLessons` at the reached IP clock and
`okT := fun now => now = T` (`T.val < U64.max`). -/
theorem AdmittedClockJoinedBundle.outerJoinLessonsAtFresh (bundle : BundleAt headerGuard) (T : U64) (hCap : T.val < U64.max) :
    JoinLessons (networkTakes R MB) (transportsTakes Tcp Udp)
      (networkTold R MB) (transportsLearns Tcp Udp)
      (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T)))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp (fun _ _ => True) (fun _ _ => True))
      (fun now => now = T) (fun _ => True) := by
  refine ⟨⟨⟨bundle.join.learned, ?_⟩, ?_, fun _ held => bundle.join.held trivial held⟩,
    fun _ hL hR hi => bundle.join.compat trivial hL hR hi⟩
  · rintro l h now x hnow ⟨hC, hc, heq⟩ hv
    subst now
    obtain ⟨hcBase, hclk⟩ := chainInv_ipFresh_to_base hc
    obtain ⟨l', htold, ⟨hC', hc', heq'⟩⟩ := bundle.join.told trivial ⟨hC, hcBase, heq⟩ hv
    obtain ⟨u', hptb, rfl⟩ := network_told_eq htold
    exact ⟨_, htold, hC', chainInv_ipFresh_of_base hc' (hclk.of_path_too_big hCap hptb), heq'⟩
  · rintro l l' h h' now x k hnow held hrel ⟨hC', hc', heq'⟩ hv
    subst now
    obtain ⟨heldBase, hclk⟩ := heldOn_network_ipFresh_to_base held
    obtain ⟨l₁, l₂, htold, hrel', ⟨hC2, hc2, heq2⟩⟩ :=
      bundle.join.release trivial heldBase hrel ⟨hC', (chainInv_ipFresh_to_base hc').1, heq'⟩ hv
    obtain ⟨u₁, hptb, rfl⟩ := network_told_eq htold
    obtain ⟨u₂, hrelIp, rfl⟩ := network_release_eq hrel'
    exact ⟨_, _, htold, hrel', hC2, chainInv_ipFresh_of_base hc2
      ((hclk.of_path_too_big hCap hptb).of_release hCap hrelIp), heq2⟩

/-- Outer Network-Transports `JoinResolution` at the reached IP clock and
`okT := fun now => now = T`. -/
theorem AdmittedClockJoinedBundle.outerResAtFresh (bundle : BundleAt headerGuard) (T : U64) :
    JoinResolution (networkTakes R MB) (transportsTakes Tcp Udp)
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T))
      (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (fun now => now = T) where
  takeFailed := fun {s _} inv => by
    obtain ⟨invBase, hclk⟩ := chainInv_ipFresh_to_base inv
    obtain ⟨o, l', htake, inv'⟩ := bundle.res.takeFailed invBase
    have hostEq : l'.upper.host = s.upper.host := by
      dsimp only [networkTakes, chainT] at htake
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.take_failed_v6 at htake
      obtain ⟨⟨o1, u1⟩, hu1, htake⟩ := Library.bind_ok_inv htake
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at htake
      obtain ⟨_, rfl⟩ := htake
      exact ip_take_failed_v6_keeps_now hu1
    exact ⟨o, l', htake, chainInv_ipFresh_of_base inv' (hclk.of_same_host hostEq)⟩
  failed := fun token inv htake _ hU =>
    bundle.res.failed token (chainInv_ipFresh_to_base inv).1 htake trivial hU
  resolving := fun {s _} rq inv => by
    obtain ⟨invBase, hclk⟩ := chainInv_ipFresh_to_base inv
    obtain ⟨o, l', hres, inv'⟩ := bundle.res.resolving rq invBase
    have hostEq : l'.upper.host = s.upper.host := by
      dsimp only [networkTakes, chainT] at hres
      unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 at hres
      obtain ⟨⟨so, u1⟩, hhdr, hres⟩ := Library.bind_ok_inv hres
      simp only [Std.uncurry_apply_pair] at hres
      have hu1 : u1 = s.upper := ip_header_keeps_ip hhdr
      cases so with
      | Now inner =>
        obtain ⟨⟨o1, l1⟩, _, hres⟩ := Library.bind_ok_inv hres
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hres
        obtain ⟨_, rfl⟩ := hres; simp [hu1]
      | Later =>
        obtain ⟨⟨o1, u2⟩, hru, hres⟩ := Library.bind_ok_inv hres
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hres
        obtain ⟨_, rfl⟩ := hres
        change ok _ = ok (o1, u2) at hru
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hru
        simp [hu1]
      | Never _ =>
        simp only [ok.injEq, Prod.mk.injEq] at hres
        obtain ⟨_, rfl⟩ := hres; simp [hu1]
    exact ⟨o, l', hres, chainInv_ipFresh_of_base inv' (hclk.of_same_host hostEq)⟩
  waiting := fun token inv hres hDef hU' hU0 hPrep hU =>
    bundle.res.waiting token (chainInv_ipFresh_to_base inv).1 hres hDef hU' hU0 hPrep hU

/-- Instantiated inner Link-IP `Lawful` at `okT := fun now => now = T`, reusing
`LayerJoin.chain_lawful` verbatim on the unmodified native `networkTakes R MB`. -/
theorem AdmittedClockJoinedBundle.networkLawfulAtFresh (bundle : FreshBundle) (T : U64) (hCap : T.val < U64.max) :
    Lawful (networkTakes R MB) (chainApi (ipApi (ipMem R MB))) (b₁ + b₂)
      (fun _ _ => True) (pairBack bk₂)
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T))
      sz₂ sz₁d (fun now => now = T)
      (ChainInside linkTakes (ipTakes R MB) (fun _ _ => False) (fun _ _ => False)) :=
  chain_lawful (tells := StackHeadlineJoin.linkTold) (learns := StackHeadlineJoin.ipLearns (ipMem R MB))
    (StackHeadlineJoin.link_ip_lessons (ipMem R MB) (okT := fun now => now = T)).toHeldLessons
    (bundle.innerJoinCallsAtFresh T) (bundle.innerResAtFresh T)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₁.lawful)
    (Answers.weaken_okT (fun _ _ => trivial) bundle.m₁.answers)
    (bundle.m₂.lawfulAtReachedClock T hCap)
    (fun s prepared rq hd ⟨_, ⟨l, rel⟩, _⟩ h => bundle.p₂ s prepared rq hd ⟨l, _, rel⟩ h)
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁

/-- Instantiated inner Link-IP `Answers` at `okT := fun now => now = T`, reusing
`LayerJoin.chain_answers` verbatim on the unmodified native `networkTakes R MB`. -/
theorem AdmittedClockJoinedBundle.networkAnswersAtFresh (bundle : FreshBundle) (T : U64) (hCap : T.val < U64.max) :
    Answers (networkTakes R MB) (pairBack bk₂)
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T))
      (fun now => now = T) :=
  chain_answers (tells := StackHeadlineJoin.linkTold) (learns := StackHeadlineJoin.ipLearns (ipMem R MB))
    (StackHeadlineJoin.link_ip_lessons (ipMem R MB) (okT := fun now => now = T))
    (bundle.innerResAtFresh T)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₁.lawful)
    (Answers.weaken_okT (fun _ _ => trivial) bundle.m₁.answers)
    (bundle.m₂.lawfulAtReachedClock T hCap) (bundle.m₂.answersAtReachedClock T hCap) bundle.hand₁

/-- Instantiated outer four-layer `Lawful` at `okT := fun now => now = T`, reusing
`LayerJoin.chain_lawful` and `LayerJoin.pair_lawful` verbatim on the unmodified native stack. -/
theorem AdmittedClockJoinedBundle.outerLawfulAtFresh (bundle : FreshBundle) (T : U64) (hCap : T.val < U64.max) :
    Lawful
      (chainT (transportsTakes Tcp Udp) (networkTakes R MB) (networkTold R MB) (transportsLearns Tcp Udp))
      (chainApi (pairApi a₃ a₄)) (b₁ + b₂ + max b₃ b₄)
      (fun _ _ => True) (pairBackUp (fun _ _ => True) (fun _ _ => True))
      (ChainInv (networkTakes R MB) (transportsTakes Tcp Udp)
        (Unlessoned ipLessonCall ipLessonAnswer
          (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T)))
        (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
      (pairSized (fun _ _ => True) (fun _ _ => True)) sz₁d (fun now => now = T)
      (ChainInside (networkTakes R MB) (transportsTakes Tcp Udp)
        (ChainInside linkTakes (ipTakes R MB) (fun _ _ => False) (fun _ _ => False))
        (PairInside (StackHeadlineJoin.tcpTakes Tcp) (StackHeadlineJoin.udpTakes Udp)
          (fun _ _ => False) (fun _ _ => False))) :=
  let hC := bundle.networkLawfulAtFresh T hCap
  let haC := bundle.networkAnswersAtFresh T hCap
  let hP := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  let handAt : HandsOff
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x) :=
    fun s h x hc hup => bundle.hand s h x (chainInv_ipFresh_to_base hc).1 hup
  chain_lawful (bundle.outerJoinLessonsAtFresh T hCap).toHeldLessons bundle.retries
    ((bundle.outerResAtFresh T).unlessoned ipLessonCall ipLessonAnswer)
    hC.unlessoned haC.unlessoned hP (pair_padsNothing bundle.p₃.ofRel bundle.p₄.ofRel)
    bundle.hb handAt.unlessoned

/-- Instantiated outer four-layer `Answers` at `okT := fun now => now = T`, reusing
`LayerJoin.chain_answers` and `LayerJoin.pair_answers` verbatim on the unmodified native stack. -/
theorem AdmittedClockJoinedBundle.outerAnswersAtFresh (bundle : FreshBundle) (T : U64) (hCap : T.val < U64.max) :
    Answers
      (chainT (transportsTakes Tcp Udp) (networkTakes R MB) (networkTold R MB) (transportsLearns Tcp Udp))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      (ChainInv (networkTakes R MB) (transportsTakes Tcp Udp)
        (Unlessoned ipLessonCall ipLessonAnswer
          (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T)))
        (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
      (fun now => now = T) :=
  let hC := bundle.networkLawfulAtFresh T hCap
  let haC := bundle.networkAnswersAtFresh T hCap
  let hP := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  let haP := pair_answers (num := ipUpRouted)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (fun _ _ => trivial) bundle.m₄.lawful)
    (Answers.weaken_okT (fun _ _ => trivial) bundle.m₃.answers)
    (Answers.weaken_okT (fun _ _ => trivial) bundle.m₄.answers)
    ipUpRouted_total
  let handAt : HandsOff
      (ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ T))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x) :=
    fun s h x hc hup => bundle.hand s h x (chainInv_ipFresh_to_base hc).1 hup
  chain_answers (bundle.outerJoinLessonsAtFresh T hCap)
    ((bundle.outerResAtFresh T).unlessoned ipLessonCall ipLessonAnswer)
    hC.unlessoned haC.unlessoned hP haP handAt.unlessoned

#print axioms AdmittedClockJoinedBundle.networkLawfulAtFresh
#print axioms AdmittedClockJoinedBundle.networkAnswersAtFresh
#print axioms AdmittedClockJoinedBundle.outerLawfulAtFresh
#print axioms AdmittedClockJoinedBundle.outerAnswersAtFresh

end StackGlue.Poll

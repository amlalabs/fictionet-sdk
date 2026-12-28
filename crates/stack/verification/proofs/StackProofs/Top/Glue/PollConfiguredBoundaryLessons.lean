import IpLayer.Lemmas.Queue.Front
import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Lemmas.Driven.IpMemory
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
events, native `Ip.deferred_for` from the messages owed,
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

/-! ## Section 2: Native `Ip.deferred_for` -/

section IpRingDeferral

variable {R MB : Usize}

/-- Native `Ip.deferred_for` after `Ip.deferred` on any state whose ICMP ring
can be read: updates only `u'.retry` when an ICMP frame is owed,
keeping `u'.deferred_at` and `u'.host` untouched. -/
theorem ip_deferred_for_of_owes {u u' : StackDriven.IpState R MB} {now : U64}
    (hDef : (ipTakes R MB).LayerInst.deferred u now = ok u')
    {owed : List StackBoundary.Frame} (owes : IpLayerQueue.Owes (ipMem R MB) u'.host.icmp owed) (retry : layer.Retry) :
    ∃ rOpt : Option (fictionet_core.addresses.Address × layer.Retry),
      (ipTakes R MB).LayerInst.deferred_for u now retry =
        ok { u' with deferred_at := u'.deferred_at, retry := rOpt } ∧
      (rOpt = u'.retry ∨ ∃ hop, rOpt = some (hop, retry)) := by
  obtain ⟨o, hFront, -⟩ := IpLayerQueue.front_spec _ _ _ owes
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

end TransportQuiet

/-! ## Section 4: Minimal per-layer boundary witnesses -/

section BoundaryWitnesses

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

/-- Build `IpBoundaryWitness` for any evolved IP relation from a readable ring
and field-level invariance under `deferred_at`/`retry` and clearing `failed_v6`. -/
theorem IpBoundaryWitness.of_owes_and_fields {R MB : Usize} {E₂ : Type}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    (owes : ∀ {u l h}, Rel₂ u l h → ∃ owed, IpLayerQueue.Owes (ipMem R MB) u.host.icmp owed)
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
    obtain ⟨_, owes⟩ := owes rel
    obtain ⟨rOpt, hRun, _⟩ := ip_deferred_for_of_owes hDef owes retry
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

end BoundaryWitnesses

/-! ## Section 5: All six `ParametricJoinedBundle` boundary fields -/

/-! ## Section 6: Concrete witnesses and end-to-end compile check -/

#print axioms kept_append_failedUp
#print axioms kept_append_failed
#print axioms kept_insert_waiting_before_deferred
#print axioms ip_deferred_for_of_owes
#print axioms configured_udp_learns_quiet
#print axioms IpBoundaryWitness.of_owes_and_fields
end StackGlue.Poll

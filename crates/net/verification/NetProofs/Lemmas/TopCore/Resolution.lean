import LayerJoin.Effect.LayerDefaults
import LayerJoin.JoinResolutionParts
import LinkLayer.Top.Join.ResolutionFailure
import IpLayer.Effect.Ip.Unblocked
import NetProofs.Lemmas.TopCore.Instances

/-! # Resolution at the `net` stack's two joins, within the calls at `T`

`stack_meets_rfc_below` asks the two joins' `JoinResolution` for the
layers' relations within the calls at `T` (`Within`):

* Link below IP and the transports (`net_link_resolution`): the upper part
  is a chain, so only Link's two facts are asked (`JoinResolution.chainUpper`).
  Link owes no failure, and its resolution read keeps the relation its
  constructor established at the same RFC log (`link_rel_resolving`).
* IP below the transport pair (`net_ip_pair_resolution`): IP answers no
  resolution of its own, so the pair asks only that each transport take a
  failure IP handed up (`JoinResolution.pairUpper`). A token IP hands up is
  nonzero (`ip_take_failed_v6_effect`), which the transports' facts may
  use. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace NetTopCore

/-- A relation that a step keeps at the same RFC log is kept within the
calls at `T`. -/
theorem within_same_log {S E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {r : Rfc E B U W D}
    {g : List E} {T : U64} {s s' : S} {h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (keep : ∀ l, Rel s l h → Rel s' l h') (i : Within Rel r g T s h) : Within Rel r g T s' h' := by
  obtain ⟨l, rel, st⟩ := i
  exact ⟨l, keep l rel, st⟩

/-- **The Link join's resolution, within the calls at `T`.** Link owes no
resolution failure, and its resolution read keeps the relation its
constructor established (a `TopRel`, a `DisabledV6EthRel` or a
`BareIpRel`) at the same RFC log. -/
theorem net_link_resolution {B U W D : Type}
    {Rel : LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal) → Prop}
    (shape : (∃ c, Rel = Unlimited (LinkLayerTop.TopRel c)) ∨
      (∃ c, Rel = Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c)) ∨
      (∃ c, Rel = Unlimited (LinkLayerBareIp.BareIpRel c)))
    {r : Rfc _root_.Link.Calls.Ev B U W D} (g : List _root_.Link.Calls.Ev) (T : U64)
    {L U' Ab Ab' Ur Ur' Rq Rq' Q₁ A₁ Q₂ A₂ KL KU Lesson : Type}
    {lo : layer.Takes L (fictionet_interface_packets.ToIp (Slice U8)) Ab
      fictionet_interface_packets.Taken Ur Rq (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal KL}
    {up : layer.Takes U' Ab Ab' Ur Ur' Rq' Rq fictionet_interface_datagrams.SendRefusal KU}
    {I₁ : L → List (Ev (fictionet_interface_packets.ToIp (Slice U8)) Ab Rq Ur
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken Q₁ A₁
      fictionet_interface_datagrams.SendRefusal) → Prop}
    {I₂ : U' → List (Ev Ab Ab' Rq' Ur' Rq Ur Q₂ A₂ fictionet_interface_datagrams.SendRefusal) → Prop}
    {tells : layer.Told L Lesson} {learns : layer.Learns U' Lesson} {okT : U64 → Prop} :
    JoinResolution netLinkTakes (chainT up lo tells learns) (Within Rel r g T)
      (ChainInv lo up I₁ I₂) okT :=
  JoinResolution.chainUpper
    (fun {l _} i => ⟨none, l, take_failed_v6_default (fictionet_interface_packets.Frame U32)
      fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal l, by simpa using i⟩)
    (fun {l _} q ⟨log, rel, st⟩ => by
      obtain ⟨token, read, after⟩ := LinkLayerTop.link_rel_resolving shape rel q
      exact ⟨token, l, read, log, after, st⟩)

/-- A failure token IP hands up is nonzero: IP's slot reads as no failure
when it holds zero. -/
theorem ip_failed_token_nonzero {R MB : Usize} {s s' : ArrayIp R MB} {t : U128}
    (taken : (netIpTakes R MB).LayerInst.take_failed_v6 s = ok (some t, s')) : t ≠ 0#u128 := by
  have read := IpEffect.ip_take_failed_v6_effect (IpMem R MB) s
  change (netIpTakes R MB).LayerInst.take_failed_v6 s = _ at read
  rw [read] at taken
  have answer := (Prod.mk.inj (Library.ok_inj taken)).1
  split at answer
  · cases answer
  · rename_i nonzero
    obtain rfl := Option.some.inj answer
    exact nonzero

/-- **IP's join with the transport pair's resolution, within the calls at
`T`.** IP answers no resolution of its own; taking IP's failure keeps IP's
relation at the same RFC log (`ipTake`); each transport takes the nonzero
token IP hands up at `T` as its own `failed_v6` does (`tcpFailed`,
`udpFailed`). -/
theorem net_ip_pair_resolution {R MB : Usize} {E B U W D Q A : Type}
    {Rel : ArrayIp R MB → List E → List (Ev
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.IpSend U32 Unit)
      (layer.PairRefusal
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken Q A
      fictionet_interface_datagrams.SendRefusal) → Prop}
    (ipTake : ∀ {s l h}, Rel s l h → ∃ o s',
      (netIpTakes R MB).LayerInst.take_failed_v6 s = ok (o, s') ∧
        Rel s' l (h ++ o.toList.map fun t => Ev.failedUp t.val))
    {r : Rfc E B U W D} (g : List E) (T : U64)
    {A₁ B₁ Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Q₁ Q₂ X₁ X₂ KA KB : Type}
    {num : layer.Routed (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))}
    {la : layer.Takes A₁ (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab₁ (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))
      Ur₁ Rq₁ (fictionet_interface_datagrams.IpSend U32 Unit) fictionet_interface_datagrams.SendRefusal KA}
    {lb : layer.Takes B₁ (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab₂ (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))
      Ur₂ Rq₂ (fictionet_interface_datagrams.IpSend U32 Unit) fictionet_interface_datagrams.SendRefusal KB}
    {IA : A₁ → List (Ev (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab₁ Rq₁ Ur₁ (fictionet_interface_datagrams.IpSend U32 Unit)
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))
      Q₁ X₁ fictionet_interface_datagrams.SendRefusal) → Prop}
    {IB : B₁ → List (Ev (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab₂ Rq₂ Ur₂ (fictionet_interface_datagrams.IpSend U32 Unit)
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))
      Q₂ X₂ fictionet_interface_datagrams.SendRefusal) → Prop}
    (tcpFailed : ∀ {a h} (t : U128), t ≠ 0#u128 → IA a h → ∃ a',
      la.LayerInst.failed_v6 a T t = ok a' ∧ IA a' (h ++ [.failed t.val]))
    (udpFailed : ∀ {b h} (t : U128), t ≠ 0#u128 → IB b h → ∃ b',
      lb.LayerInst.failed_v6 b T t = ok b' ∧ IB b' (h ++ [.failed t.val])) :
    JoinResolution (netIpTakes R MB) (pairT num lb la) (Within Rel r g T) (PairInv num IA IB)
      (fun now => now = T) :=
  JoinResolution.pairUpper
    (fun {_ _} ⟨log, rel, st⟩ => by
      obtain ⟨o, s', took, after⟩ := ipTake rel
      exact ⟨o, s', took, log, after, st⟩)
    (resolving_v6_default (fictionet_interface_datagrams.IpSend U32 Unit)
      (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)
    (fun {_ _ _ _ _} now t _ took hT i => by
      subst hT
      exact tcpFailed t (ip_failed_token_nonzero took) i)
    (fun {_ _ _ _ _} now t _ took hT i => by
      subst hT
      exact udpFailed t (ip_failed_token_nonzero took) i)

end NetTopCore

#print axioms NetTopCore.net_link_resolution
#print axioms NetTopCore.net_ip_pair_resolution

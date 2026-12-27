import StackProofs.Top.Glue.PollStaticRouteCacheIsolation

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The path of an IPv4 Redirect. -/
def redirectPathKey (rs rd : U32) (rt : U8) : PathKey :=
  ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩

private theorem cacheAfterSend_cons (cfg : HostConfig) (st : HostPaths) (k : PathKey)
    (hop : List UInt8) :
    CacheAfterSend cfg st k hop { st with routes := ⟨k, hop⟩ :: st.routes } := by
  refine ⟨rfl, rfl, rfl, fun _ member => (List.mem_cons.mp member).symm, fun _ => ?_⟩
  simp [HostPaths.route]

/-- A send through a provisional route view, with the RFC cache effect in
the inner step and the persistent route list restored in the returned state. -/
def StaticRouteSendReplay (cfg : HostConfig) (q : Whole.State)
    (redir : Option (U32 × U32 × U8 × U32)) (family : Bool)
    (ev : Whole.Ev) (after : Whole.State) : Prop :=
  ∃ transient, Whole.Step cfg ipChoices
    { q with paths := staticRoutePathView q.paths redir family } ev transient ∧
    after = { transient with paths := { transient.paths with routes := q.paths.routes } }

/-- The same for an IPv4 send, without the rule on its Identification: that rule reads every
datagram the host sent, and the form asks it of the whole list (`CountedIds4`). -/
def StaticRouteSendReplay4 (cfg : HostConfig) (q : Whole.State)
    (redir : Option (U32 × U32 × U8 × U32)) (ev : Whole.Ev) (after : Whole.State) : Prop :=
  ∃ transient, Whole.StepAnyIds4 cfg ipChoices
    { q with paths := staticRoutePathView q.paths redir false } ev transient ∧
    after = { transient with paths := { transient.paths with routes := q.paths.routes } }

/-- Replay the exact IPv4 wire list, including fragmentation, from the
datagram, PMTU and identification evidence and the chosen first hop. -/
theorem staticRouteSendReplay_send4 {c : Config} {cfg : HostConfig} {q : Whole.State}
    {redir : Option (U32 × U32 × U8 × U32)} {now clock : Nat} {req : Send}
    {hop : List UInt8} {datagram : Ipv4Datagram} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame} {keep : Nat → Bool}
    (valid : RoutedPaths c redir q.paths)
    (mayForget : ∀ i, keep i = false → (q.pmtu4.entry i).isSome = true →
      Ipv4PmtuIncreaseAllowed now (q.pmtu4.tooBigAt i) none)
    (built : Ipv4Built cfg clock req datagram
      (floorHeld := (q.pmtu4.keep keep).floorHeld (addr4 req.destination)))
    (receiverFits : cfg.discover4 = true → datagram.header.totalLength.toNat ≤ req.receiverLimit.getD 576)
    (wireFacts : let mtu := Whole.sendLimit4 cfg q.paths q.pmtu4 req
      (datagram.header.totalLength.toNat ≤ mtu ∧ wire = [datagram]) ∨
      (cfg.discover4 = true ∧ datagram.header.df = true ∧ mtu < datagram.header.totalLength.toNat ∧
        datagram.header.totalLength.toNat ≤ cfg.mtu4 ∧ IncreaseAllowed cfg q.paths now (sendKey req) ∧
        wire = [datagram]) ∨
      (mtu < datagram.header.totalLength.toNat ∧ Ipv4Fragmentation mtu datagram wire))
    (first : FirstHop cfg (staticRoutePathView q.paths redir false) (sendKey req) hop)
    (hands : HandsLink4 cfg (.sent hop wire) frames)
    (alive : 0 < cfg.mdl) :
    let after := { q with sent4 := q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·) }
    StaticRouteSendReplay4 cfg q redir (.send4 now clock req (.sent hop wire) frames .sent) after ∧
      RoutedPaths c redir after.paths := by
  let view := staticRoutePathView q.paths redir false
  let key := sendKey req
  have family : key.ipv6 = false := built.1
  let transientPaths : HostPaths := { view with routes := ⟨key, hop⟩ :: view.routes }
  let transient : Whole.State := { q with
    paths := transientPaths
    sent4 := q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·) }
  have cache := cacheAfterSend_cons cfg view key hop
  have restore : ({ transientPaths with routes := q.paths.routes } : HostPaths) = q.paths :=
    (staticRoutePathView_restore (k := key) valid (by simpa [family] using cache)).2
  have replay : Whole.StepAnyIds4 cfg ipChoices { q with paths := view }
      (.send4 now clock req (.sent hop wire) frames .sent) transient := by
    refine .of_empty (q₁ := { transient with sent4 := wire.head?.toList.map (now, cfg.mdl, ·) })
      (Whole.StepSend4Facts.step (paths := transientPaths)
        ⟨(by intro impossible; cases impossible), ?_, hands, rfl, ?_, ?_⟩)
    · exact ⟨keep, mayForget, datagram, ⟨built, first, cache, receiverFits⟩, wireFacts⟩
    · cases wire with
      | nil => exact Whole.uniqueEach_nil
      | cons head rest => exact (Whole.uniqueEach_single now cfg.mdl head).2 alive
    · cases wire <;> rfl
  exact ⟨⟨transient, replay, congrArg (fun paths => { transient with paths := paths }) restore.symm⟩, valid⟩

/-- Replay a single IPv6 frame using the provisional cache. The persistent
state records the same source and destination pair and retains its PMTU. -/
theorem staticRouteSendReplay_send6 {c : Config} {cfg : HostConfig} {q : Whole.State}
    {redir : Option (U32 × U32 × U8 × U32)} {now : Nat} {req : Send} {frame : StackBoundary.Frame}
    (valid : RoutedPaths c redir q.paths) (family : req.ipv6 = true)
    (sent : Whole.Sends6 cfg req frame)
    (df : Ipv6DontFragmentHonored req [frame] .sent)
    (nd : Ipv6NdNoFragment req [frame])
    (first : FirstHop (q.cfg6 cfg) (staticRoutePathView q.paths redir true)
      (Whole.key6 frame.bytes) frame.nextHop)
    (size : Ipv6PacketSizeAllowed (q.cfg6 cfg) q.paths now (Whole.key6 frame.bytes) frame.bytes.length)
    (linkSize : frame.bytes.length ≤ (q.cfg6 cfg).mtu6)
    (tos : frame.tos = trafficClass6 frame.bytes) :
    let after := { q with sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
    StaticRouteSendReplay cfg q redir true (.send6 now req [frame] .sent) after ∧
      RoutedPaths c redir after.paths := by
  let view := staticRoutePathView q.paths redir true
  let key := Whole.key6 frame.bytes
  let transientPaths : HostPaths := { view with routes := ⟨key, frame.nextHop⟩ :: view.routes }
  let transient : Whole.State := { q with
    paths := transientPaths
    sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  have cache := cacheAfterSend_cons (q.cfg6 cfg) view key frame.nextHop
  have restore : ({ transientPaths with routes := q.paths.routes } : HostPaths) = q.paths :=
    (staticRoutePathView_restore (k := key) valid cache).2
  have replay : Whole.Step cfg ipChoices { q with paths := view } (.send6 now req [frame] .sent)
      transient := by
    refine Whole.StepSend6Facts.step (paths := transientPaths) (sent6Frag' := q.sent6Frag)
      ⟨family, by decide, Or.inl ⟨by simp, rfl⟩, df, nd, ?_, rfl⟩
    exact Or.inr (Or.inl ⟨frame, rfl, sent, ⟨first, cache, size, linkSize, tos⟩, rfl⟩)
  exact ⟨⟨transient, replay, congrArg (fun paths => { transient with paths := paths }) restore.symm⟩, valid⟩

#print axioms StaticRouteSendReplay
#print axioms staticRouteSendReplay_send4
#print axioms staticRouteSendReplay_send6

end StackGlue.Poll

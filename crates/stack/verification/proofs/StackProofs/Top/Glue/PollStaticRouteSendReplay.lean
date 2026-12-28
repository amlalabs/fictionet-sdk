import StackProofs.Top.Glue.PollStaticRouteCacheIsolation

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The path of an IPv4 Redirect. -/
def redirectPathKey (rs rd : U32) (rt : U8) : PathKey :=
  ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩

/-- A route cache may take up any path that was sent on. -/
theorem cacheAfterSend_exists (cfg : HostConfig) (st : HostPaths) (k : PathKey) (hop : List UInt8) :
    ∃ entries, CacheAfterSend cfg st k hop { st with routes := entries } := by
  cases found : (st.route k).filter (decide <| ·.gateway = hop) with
  | none =>
    exact ⟨⟨k, hop, none⟩ :: st.routes, rfl, rfl, rfl, fun _ member => (List.mem_cons.mp member).symm, fun _ => by
      rw [found]; simp [HostPaths.route]⟩
  | some e =>
    exact ⟨st.routes, rfl, rfl, rfl, fun _ => .inl, fun _ => by
      rw [found]; exact (Option.filter_eq_some_iff.mp found).1⟩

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
    {router : U32} {redir : Option (U32 × U32 × U8 × U32)} {now clock : Nat} {req : Send}
    {hop : List UInt8} {datagram : Ipv4Datagram} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame} {keep : Nat → Bool}
    (valid : RoutedPaths c redir router q.paths)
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
      RoutedPaths c redir router after.paths := by
  let view := staticRoutePathView q.paths redir false
  let key := sendKey req
  have family : key.ipv6 = false := built.1
  obtain ⟨entries, cache⟩ := cacheAfterSend_exists cfg view key hop
  let transientPaths : HostPaths := { view with routes := entries }
  let transient : Whole.State := { q with
    paths := transientPaths
    sent4 := q.sent4 ++ wire.head?.toList.map (now, cfg.mdl, ·) }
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

#print axioms StaticRouteSendReplay
#print axioms staticRouteSendReplay_send4

end StackGlue.Poll

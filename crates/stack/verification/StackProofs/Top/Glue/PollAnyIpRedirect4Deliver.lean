import IpLayer.Effect.V4.DeliverIcmp
import StackProofs.Top.Glue.PollAnyIpRedirect4
import IpLayer.Top.Routes.Select4

/-! # Delivery of a whole IPv4 Redirect, with `any_ip` on or off

Native code accepts the datagram at its stored clock, drops the owed messages that no longer
fit their paths, moves the clock, and reads the path quoted at the new clock. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4 IpLayerFrontFitting IpLayerReassemble IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState R MB} {q : Whole.State} {st : IpEvolvedState}

open IpLayerTop.IpEvolvedState in
/-- The host's own reading of its source addresses is the state's. -/
theorem _root_.IpLayerTop.IpEvolvedState.takenFrom4_view {st : IpEvolvedState} {view : IpAdmissionView}
    (anyIp : view.config.any_ip = st.anyIp) (addresses : view.addresses4 = st.addrs4)
    (routes : view.routes4 = st.routes4) (source destination : U32) :
    st.takenFrom4 view.stored source destination = view.takenFrom4 source destination := by
  unfold takenFrom4 IpAdmissionView.takenFrom4
  rw [takes4_view anyIp addresses routes, ← addresses]
  rfl

/-- What `v4.handle_redirect` did is the answer and the rerouting of the Redirect's event at
the host's stored clock, in every state with the host's addresses and routes. -/
theorem RoutedRedirectTaken.event {w : List UInt8} {link : StackBoundary.LinkCast} {sender : U32} {msg : Slice U8}
    {asked : TakenAddress} {arrived : U64}
    (did : RoutedRedirectTaken c e4 e6 r4 r6 g4 g6 s q s.host.now.val w link sender msg arrived asked)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ (h' : StackHost R MB) (act : Icmp4Action) (paths : HostPaths) (owed : List StackBoundary.Frame)
      (sg : Option U32) (taken : RedirectTaking),
      v4.handle_redirect (ipMem R MB) s.host sender msg = ok h' ∧ h'.now = s.host.now ∧
      h'.limit.last = s.host.limit.last ∧ taken.arrived = arrived ∧ taken.asked = asked ∧
      (∀ gw, sg = some gw → ∃ dst, LongestPrefixRoute4 (r4.map toSpecRoute4) dst s.host.now.val (some gw.bv)) ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := paths, owed := owed } ∧
      (r4 = [] ∨ NoStaleRoute4 (redirOf h') paths) ∧
      (∀ e ∈ paths.routes, e.key.ipv6 = true → e ∈ q.paths.routes) ∧
      ∀ {c₀ : Config} {st : IpEvolvedState}, st.hostConfig c₀ = hostOf c e4 e6 g4 g6 → st.anyIp = c.any_ip →
        st.addrs4 = e4 → st.routes4 = r4 → st.q.paths = q.paths →
        (asked = {} ∨ (arrived.val = st.q.aged ∨ arrived.val = s.host.now.val ∨
          (st.q.aged = s.host.now.val ∧ arrived.val ≤ s.host.now.val)) ∧ st.Taking c₀ arrived asked (some w)) →
        RedirectAnswer4 c₀ st s.host.now.val w link act sg taken paths ∧
        RedirectRerouted4 c₀ st s.host.now.val paths q.owed owed := by
  obtain ⟨h', act, paths, owed, run, now_, limit, answer, inv', moved, stale, keep⟩ := did
  obtain ⟨_, viewCfg, viewAddrs, viewRoutes⟩ := inv.reading
  refine ⟨h', act, paths, owed, selectRoute4 r4 (wireDestination4 ((payload4 w).drop 8)) s.host.now,
    (ipAdmissionView s.host).redirectTaking arrived asked w, run, now_, limit, rfl, rfl, ?_, inv', stale, keep,
    fun cfg anyIp addresses routes4 paths_ askedOk => ?_⟩
  · intro gw is
    have longest := selectRoute4_longest (s.host.routes4.to_slice.val.take s.host.routes4_len.val)
      (wireDestination4 ((payload4 w).drop 8)) s.host.now
    have listed : s.host.routes4.to_slice.val.take s.host.routes4_len.val = r4 := by
      rw [Array.val_to_slice]; exact inv.routes4Take
    rw [listed, is] at longest
    exact ⟨_, longest⟩
  rename_i st
  have same_ (a b : U32) : st.takenFrom4 s.host.now a b = (ipAdmissionView s.host).takenFrom4 a b :=
    IpEvolvedState.takenFrom4_view (view := ipAdmissionView s.host) (by rw [viewCfg, anyIp])
      (by rw [viewAddrs, addresses]) (by rw [viewRoutes, routes4]) a b
  refine ⟨⟨⟨askedOk, s.host.now, rfl, by rw [routes4], ?_, (same_ _ _).symm⟩, ?_⟩, ?_⟩
  · unfold IpEvolvedState.takenQuote4
    simp only [same_, addresses, ← viewAddrs]
    rfl
  · rw [cfg, paths_]; exact answer
  · unfold RedirectRerouted4
    rw [cfg, routes4]
    exact moved.imp fun f f' ⟨bytes, tos, hop⟩ => ⟨bytes, tos, hop.imp id fun ⟨a, b, first⟩ =>
      .inr ⟨s.host.now, a, b, rfl, by rw [same_]; exact first⟩⟩

/-- A validated Redirect to an address held, joined or taken in: its event happens at the moved
clock, whatever the host owes. -/
theorem native_v4_deliver_redirect_taking
    (cfg : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (anyIp : st.anyIp = c.any_ip) (addresses : st.addrs4 = e4) (routes4 : st.routes4 = r4)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (now : U64) (moved_ : r4 = [] ∨ now.val ≤ s.host.now.val) (normalized : callNow now = now) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (h : fictionet_proto_ip.ipv4.Header)
    (taken : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hwh : Whole4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (haddr : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf link))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val)) (htl : h.total_len.val = v4TotalLength (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val)) (hpr : h.protocol.val = v4Protocol (wire p.val)) (icmp : h.protocol = 1#u8)
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (h8 : 8 ≤ (payload4 (wire p.val)).length) (hcv : ChecksumVerifies (payload4 (wire p.val)))
    (ht5 : byteAt (payload4 (wire p.val)) 0 = 5) (cast : v4.Cast4) :
    let t := max now.val s.host.now.val
    ∃ (host' : StackHost R MB) (sg : Option U32) (action : Icmp4Action) (paths : HostPaths)
        (owed : List StackBoundary.Frame) (taking : RedirectTaking),
      v4.deliver (ipMem R MB) s.host now h { cast := cast, link := link } p = ok (.Done, host') ∧
      taking.arrived = s.host.now ∧ taking.asked = takenFor4 s.host (wire p.val) ∧
      host'.now.val = t ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { q with paths := paths, owed := owed } ∧
      (r4 = [] ∨ NoStaleRoute4 (redirOf host') paths) ∧ host'.limit.last = s.host.limit.last ∧
      IpNativeRoutedStep c₀ { st with q := q }
        (.routedRedirect4 t none (wire p.val) (castOf link) action sg taking)
        { st with q := { q with paths := paths, owed := owed } } := by
  let mem := ipMem R MB; let t := max now.val s.host.now.val
  have hlen : (wire p.val).length = p.length := wire_length p.val
  have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, icmp]; rfl
  have hhl_tl : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
  have htl_le : v4TotalLength (wire p.val) ≤ p.length := by rw [← hlen]; exact hwf.fields.total_le_len
  obtain ⟨msg, hmsg_op, hmsg_eq, _⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := h.header_len, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice h.header_len.val h.total_len.val ∧ sl.length = h.total_len.val - h.header_len.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hmsg_w : wire msg.val = payload4 (wire p.val) := by
    rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
  have hmsg_wlen : (payload4 (wire p.val)).length = msg.length := by rw [← hmsg_w, wire_length]
  obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
  have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire p.val)) := by rw [← hmsg_w]; exact hcsum_iff
  have h8m : 8 ≤ msg.length := by omega
  have sumZero : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
  obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
  have hbt0 : byteAt (payload4 (wire p.val)) 0 = kind.val := by
    rw [← hmsg_w, hkind_eq]; unfold byteAt wire
    simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
  have kindEq : kind = 5#u8 := UScalar.eq_of_val_eq (hbt0.symm.trans ht5)
  have isRedirect : IpEffect.IcmpDatagram h p msg 0#u16 :=
    ⟨taken, icmp, hmsg_op, by rw [hcsum_op, sumZero]⟩
  have normalizedVal : min now.val (U64.max - 1) = now.val := by rw [← callNow_val, normalized]
  obtain ⟨eff, host1, ticks, clock, effVal, _, _, limit, _, _, redirect, beforeRedirect⟩ := native_routed_tick_and_set_now4 hinv now
  have atTime : host1.now.val = t := by rw [clock, effVal, normalizedVal]
  have noStale' : r4 = [] ∨ NoStaleRoute4 (redirOf host1) q.paths := by rw [redirect]; exact hns
  obtain ⟨d, meaning, payload⟩ := hmean_ex
  obtain ⟨no6, plain, _⟩ := takenFor4_named (host := s.host) (p := wire p.val)
  have taking0 := takenFor4_taking (st := st) (p := wire p.val) hinv cfg anyIp addresses routes4
    (some (wire p.val)) fun _ is => ⟨(Option.some.inj is).symm, hwf.1⟩
  have still : r4 = [] ∨ host1.now = s.host.now :=
    moved_.imp id fun before => UScalar.eq_of_val_eq (atTime.trans (Nat.max_eq_right before))
  have did := native_v4_redirect_taking beforeRedirect noStale' (wire p.val) hwf hwh hclean hp1v
    (castOf link) no6 plain (fun _ named => takenFor4_sent hinv beforeRedirect still named) haddr d meaning payload h.source hsrc msg hmsg_w h8m hcv ht5 host1.now.val s.host.now
  obtain ⟨host', action, paths, owed, sg, taking', redirected, nowKept, limitKept, arrivedIs, askedIs, selected,
    inv, stale, keep, told⟩ := did.event beforeRedirect
  obtain ⟨answer, moved⟩ := told (st := { st with q := q }) cfg anyIp addresses routes4 rfl
    (.inr ⟨.inl aged.symm, taking0⟩)
  have run : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host') := by
    rw [IpEffect.deliver_redirect_eq mem s.host now _ isRedirect h8m (by rw [hkind_op, kindEq]),
      show IpEffect.ticked4 mem s.host now = ok host1 from ticks, bind_ok, redirected]
    exact bind_ok _ _
  have recv : RecvIcmp4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none)
      (takenFor4 s.host (wire p.val))) (wire p.val) (castOf link) .none :=
    RecvIcmp4QuotedFields.none_of fun quoted => by
      have quote := quoted.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at quote; cases quote
  refine ⟨host', sg, action, paths, owed, taking', run, arrivedIs, askedIs,
    (congrArg (fun time : U64 => time.val) nowKept).trans atTime, inv, stale,
    by rw [limitKept]; exact congrArg (fun lim => lim.last) limit, ?_⟩
  show IpNativeRoutedStep c₀ _ (.routedRedirect4 t none _ _ _ _ _) _
  rw [← atTime]
  unfold IpNativeRoutedStep RoutedOver
  dsimp only
  rw [cfg, askedIs]
  exact ⟨hp1v, ⟨hwf, hwh, haddr, hclean⟩, taken_source_route_allowed taken, recv, by rw [routes4]; exact selected, paths, owed, answer, moved,
    keep, rfl⟩

#print axioms RoutedRedirectTaken.event
#print axioms native_v4_deliver_redirect_taking

end StackGlue.Poll

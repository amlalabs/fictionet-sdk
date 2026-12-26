import StackProofs.Top.Glue.PollNetTraceReceiveLimitArp
import LinkLayer.Effect.ReceiveLimit.RouterAdvertised
import StackProofs.Top.Glue.PollNetTraceReceiveLimitSolicited

/-! The receive-policy projection through IPv6 discovery. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll

private theorem unbounded_owe_up {link out : ArrayLink} {item : OwedUp} {queued : Bool}
    (run : Link.owe_up Mem link item = ok (queued, out)) :
    Link.owe_up Mem (unboundedReceive link) item = ok (queued, unboundedReceive out) ∧
      out.receive_limit = link.receive_limit := by
  have atLimit (limit : Usize) :
      Link.owe_up Mem (ReceiveLimit.withLimit limit link) item =
        (ReceiveLimit.oweUpN Mem (ReceiveLimit.withLimit 0#usize link) item >>=
          fun r => ok (ReceiveLimit.limitSnd limit r)) := by
    cases link
    exact ReceiveLimit.oweUp_limit ..
  have native := atLimit link.receive_limit
  rw [show ReceiveLimit.withLimit link.receive_limit link = link from rfl, run] at native
  obtain ⟨⟨_, _⟩, normalized, same⟩ := Library.bind_ok_inv native.symm
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
  change Link.owe_up Mem (ReceiveLimit.withLimit core.num.Usize.MAX link) item = _ ∧ _
  rw [atLimit, normalized, bind_tc_eq, Std.bind_ok]
  exact ⟨rfl, rfl⟩

theorem unbounded_receive_found_duplicate {link out : ArrayLink} {slot : Usize}
    (run : discovery.Link.found_duplicate Mem link slot = ok out) :
    discovery.Link.found_duplicate Mem (unboundedReceive link) slot = ok (unboundedReceive out) ∧
      out.receive_limit = link.receive_limit := by
  unfold discovery.Link.found_duplicate at run ⊢
  have same : (unboundedReceive link).nd = link.nd := rfl
  rw [same]
  iterate 2
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    rw [read, Std.bind_ok]
  iterate 4
    obtain ⟨⟨_, _⟩, opened, run⟩ := Library.bind_ok_inv run
    rw [opened, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
  obtain ⟨_, updated, run⟩ := Library.bind_ok_inv run
  rw [updated, Std.bind_ok]
  obtain ⟨⟨_, _⟩, queued, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain rfl := (Library.ok_inj run).symm
  obtain ⟨written, limit⟩ := unbounded_owe_up queued
  erw [written, Std.bind_ok]
  exact ⟨rfl, limit⟩

/-- The direct neighbour-table update used by advertisements and redirects. -/
def ReceivePolicyApplySix : Prop :=
  ∀ {link out : ArrayLink} {now : U64} {target : U128} {entry : Option nd.Entry}
    {actions : nd.Actions} {confirmed : discovery.Confirmed},
    discovery.Link.apply6 Mem link now target entry actions confirmed = ok out →
      discovery.Link.apply6 Mem (unboundedReceive link) now target entry actions confirmed =
        ok (unboundedReceive out) ∧ out.receive_limit = link.receive_limit

theorem unbounded_receive_apply_six : ReceivePolicyApplySix := by
  intro before after now target entry actions confirmed run
  have kept : ReceiveLimit.Kept (fun link : ArrayLink =>
      discovery.Link.apply6 Mem link now target entry actions confirmed) :=
    ReceiveLimit.kept_of_free
      (call := fun link => discovery.Link.apply6 Mem link now target entry actions confirmed)
      (callN := fun link => ReceiveLimit.apply6N Mem link now target entry actions confirmed)
      (by rintro ⟨⟩ limit; exact ReceiveLimit.apply6_limit ..)
  obtain ⟨projected, same⟩ := kept run
  exact ⟨projected core.num.Usize.MAX, same⟩

theorem unbounded_receive_redirected (apply : ReceivePolicyApplySix)
    {link out : ArrayLink} {now : U64} {target destination : U128}
    {address : Option (Std.Array U8 6#usize)}
    (run : discovery.Link.redirected Mem link now target destination address = ok out) :
    discovery.Link.redirected Mem (unboundedReceive link) now target destination address =
      ok (unboundedReceive out) ∧ out.receive_limit = link.receive_limit := by
  unfold discovery.Link.redirected at run ⊢
  have nd (before : ArrayLink) : (unboundedReceive before).nd = before.nd := rfl
  rw [nd]
  obtain ⟨_, role, run⟩ := Library.bind_ok_inv run
  rw [role, Std.bind_ok]
  split at run <;> rename_i router <;> simp only [router, Bool.false_eq_true, ↓reduceIte]
  · obtain rfl := (Library.ok_inj run).symm
    exact ⟨rfl, rfl⟩
  · iterate 2
      obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
      rw [read, Std.bind_ok]
    obtain ⟨_, updated, run⟩ := Library.bind_ok_inv run
    obtain ⟨projected, kept⟩ := apply updated
    rw [projected, Std.bind_ok, nd]
    obtain ⟨_, destination, run⟩ := Library.bind_ok_inv run
    rw [destination, Std.bind_ok]
    obtain rfl := (Library.ok_inj run).symm
    exact ⟨rfl, kept⟩

theorem unbounded_receive_advertised (apply : ReceivePolicyApplySix)
    {link out : ArrayLink} {now : U64} {target : U128} {flags : Bool × Bool × Bool}
    {address : Option (Std.Array U8 6#usize)}
    (run : discovery.Link.advertised Mem link now target flags address = ok out) :
    discovery.Link.advertised Mem (unboundedReceive link) now target flags address =
      ok (unboundedReceive out) ∧ out.receive_limit = link.receive_limit := by
  have sameNd : (unboundedReceive link).nd = link.nd := rfl
  obtain ⟨router, solicit, overrides⟩ := flags
  have update {answer : ArrayLink}
      (ran : (do
        let entry ← nd.Nd.entry Mem link.nd target
        let (entry, actions) ← nd.na_update router solicit overrides address entry
        let confirmed ← if solicit then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No
        discovery.Link.apply6 Mem link now target entry actions confirmed) = ok answer) :
      (do
        let entry ← nd.Nd.entry Mem link.nd target
        let (entry, actions) ← nd.na_update router solicit overrides address entry
        let confirmed ← if solicit then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No
        discovery.Link.apply6 Mem (unboundedReceive link) now target entry actions confirmed) =
        ok (unboundedReceive answer) ∧ answer.receive_limit = link.receive_limit := by
    obtain ⟨_, read, ran⟩ := Library.bind_ok_inv ran
    rw [read, Std.bind_ok]
    obtain ⟨⟨_, _⟩, updated, ran⟩ := Library.bind_ok_inv ran
    rw [updated, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at ran ⊢
    obtain ⟨_, known, ran⟩ := Library.bind_ok_inv ran
    rw [known, Std.bind_ok]
    exact apply ran
  unfold discovery.Link.advertised at run ⊢
  rw [sameNd]
  obtain ⟨_, found, run⟩ := Library.bind_ok_inv run
  rw [found, Std.bind_ok]
  split at run <;> rename_i owned <;> simp only [owned, ↓reduceIte]
  · obtain ⟨entries, read, run⟩ := Library.bind_ok_inv run
    change Std.Array.Insts.CoreConvertAsRefSlice.as_ref link.nd.own = ok entries at read
    rw [read, Std.bind_ok]
    obtain ⟨_, own, run⟩ := Library.bind_ok_inv run
    rw [own, Std.bind_ok]
    obtain ⟨⟨_, _⟩, state, run⟩ := Library.bind_ok_inv run
    rw [state, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    split at run <;> rename_i duplicated <;> simp only [duplicated, ↓reduceIte]
    · exact unbounded_receive_found_duplicate run
    · obtain ⟨_, ready, run⟩ := Library.bind_ok_inv run
      rw [ready, Std.bind_ok]
      split at run <;> rename_i assigned <;> simp only [assigned, ↓reduceIte]
      · obtain rfl := (Library.ok_inj run).symm
        exact ⟨rfl, rfl⟩
      · exact update run
  · exact update run

/-- The real discovery call preserves its decision and the retained finite
receive policy across native maintenance and all ICMPv6 handlers. -/
theorem unbounded_receive_discovery
    {link out : ArrayLink} {now : U64} {source : Std.Array U8 6#usize} {bytes : Slice U8}
    {handled : Bool}
    (run : discovery.Link.discovery Mem link now source bytes = ok (handled, out)) :
    discovery.Link.discovery Mem (unboundedReceive link) now source bytes =
      ok (handled, unboundedReceive out) ∧ out.receive_limit = link.receive_limit := by
  have disabled : Link.ipv6_disabled Mem (unboundedReceive link) = Link.ipv6_disabled Mem link := rfl
  have due : (unboundedReceive link).due = link.due := rfl
  have mtu (before : ArrayLink) : (unboundedReceive before).device_mtu = before.device_mtu := rfl
  have sameNd (before : ArrayLink) : (unboundedReceive before).nd = before.nd := rfl
  have owedLen (before : ArrayLink) : (unboundedReceive before).owed_len = before.owed_len := rfl
  unfold discovery.Link.discovery at run ⊢
  rw [disabled, due]
  obtain ⟨_, enabled, run⟩ := Library.bind_ok_inv run
  rw [enabled, Std.bind_ok]
  split at run <;> rename_i off <;> simp only [off, ↓reduceIte]
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl⟩
  · obtain ⟨head, decoded, run⟩ := Library.bind_ok_inv run
    rw [decoded, Std.bind_ok]
    cases head with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨rfl, rfl⟩
    | some envelope =>
      obtain ⟨timed, tick, run⟩ := Library.bind_ok_inv run
      have timeFrame :
          (if now ≥ link.due then discovery.Link.timers Mem (unboundedReceive link) now
            else ok (unboundedReceive link)) = ok (unboundedReceive timed) ∧
          timed.receive_limit = link.receive_limit := by
        split at tick <;> rename_i due <;> simp only [due, ↓reduceIte]
        · exact unboundedReceive_timers tick
        · obtain rfl := (Library.ok_inj tick).symm
          exact ⟨rfl, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [timeFrame.1, Std.bind_ok, sameNd, mtu, owedLen]
      iterate 2
        obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
        rw [read, Std.bind_ok]
      split at run <;> rename_i ignored <;> simp only [ignored, ↓reduceIte]
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, timeFrame.2⟩
      · obtain ⟨_, owned, run⟩ := Library.bind_ok_inv run
        rw [owned, Std.bind_ok]
        obtain ⟨dests, destinations, run⟩ := Library.bind_ok_inv run
        change Std.Array.Insts.CoreConvertAsRefSlice.as_ref timed.nd.dests = ok dests at destinations
        rw [destinations, Std.bind_ok]
        obtain ⟨cache, neighbours, run⟩ := Library.bind_ok_inv run
        change Std.Array.Insts.CoreConvertAsRefSlice.as_ref timed.nd.cache = ok cache at neighbours
        rw [neighbours, Std.bind_ok]
        obtain ⟨routes, routers, run⟩ := Library.bind_ok_inv run
        change Std.Array.Insts.CoreConvertAsRefSlice.as_ref timed.nd.routers = ok routes at routers
        rw [routers, Std.bind_ok]
        obtain ⟨decoded, read, run⟩ := Library.bind_ok_inv run
        rw [read, Std.bind_ok]
        cases decoded with
        | none =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨rfl, timeFrame.2⟩
        | some packet =>
          obtain ⟨settled, expired, run⟩ := Library.bind_ok_inv run
          have expiry :
              (if timed.owed_len > 0#usize then
                discovery.Link.expire_anycast_owed Mem (unboundedReceive timed) now
              else ok (unboundedReceive timed)) = ok (unboundedReceive settled) ∧
                settled.receive_limit = timed.receive_limit := by
            split at expired <;> rename_i pending <;> simp only [pending, ↓reduceIte]
            · exact unboundedReceive_expire_anycast_owed expired
            · obtain rfl := (Library.ok_inj expired).symm
              exact ⟨rfl, rfl⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [expiry.1, Std.bind_ok]
          have before := expiry.2.trans timeFrame.2
          cases header : packet.header <;> simp only [header] at run ⊢
          case RouterSolicitation =>
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact ⟨rfl, before⟩
          case RouterAdvertisement =>
            obtain ⟨_, accepted, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            obtain ⟨projected, same⟩ := LinkReceiveLimit.unboundedReceive_router_advertised accepted
            rw [projected, Std.bind_ok]
            exact ⟨rfl, same.trans before⟩
          case NeighborSolicitation =>
            obtain ⟨_, accepted, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            obtain ⟨projected, same⟩ := unboundedReceive_solicited accepted
            rw [projected, Std.bind_ok]
            exact ⟨rfl, same.trans before⟩
          case NeighborAdvertisement =>
            obtain ⟨_, accepted, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            obtain ⟨projected, same⟩ := unbounded_receive_advertised unbounded_receive_apply_six accepted
            rw [projected, Std.bind_ok]
            exact ⟨rfl, same.trans before⟩
          case Redirect =>
            obtain ⟨_, accepted, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            obtain ⟨projected, same⟩ := unbounded_receive_redirected unbounded_receive_apply_six accepted
            rw [projected, Std.bind_ok]
            exact ⟨rfl, same.trans before⟩

/-- Every frame that passes the actual receive limit has a comparison run
with the same native answer. The actual returned Link retains its original
limit and all other returned fields are identical. -/
theorem public_receive_fitting_of_run {link out : ArrayLink} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (fits : frame.bytes.length ≤ link.receive_limit.val)
    (run : linkTakes.arrive link now frame = ok (answer, out)) :
    linkTakes.arrive (unboundedReceive link) now frame =
      ok (answer, unboundedReceive out) ∧ out.receive_limit = link.receive_limit := by
  let control : ReceivePolicyControl :=
    { arp := unbounded_receive_arp_frame unboundedReceive_timers unboundedReceive_prune_owed
      discover := unbounded_receive_discovery }
  exact public_receive_fitting control.client fits run

#print axioms unbounded_receive_found_duplicate
#print axioms unbounded_receive_apply_six
#print axioms unbounded_receive_redirected
#print axioms unbounded_receive_advertised
#print axioms unbounded_receive_discovery
#print axioms public_receive_fitting_of_run

end StackGlue.Poll

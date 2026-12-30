import LinkLayer.Effect.ReceiveLimit.Arp
import LinkLayer.Effect.ReceiveLimit.RouterAdvertised
import LinkLayer.Effect.ReceiveLimit.Solicited
import LinkLayer.Effect.Discovery.Host

/-! The receive-policy projection through IPv6 discovery. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState LinkMarkFree

set_option autoImplicit false

namespace LinkReceiveLimit

variable {lm : _root_.Link.Calls.LinkMemory}

variable (limit : Usize)

private theorem unbounded_owe_up {link out : lm.State} {item : OwedUp} {queued : Bool}
    (run : Link.owe_up lm.mem link item = ok (queued, out)) :
    Link.owe_up lm.mem (withLimit limit link) item = ok (queued, withLimit limit out) ∧
      out.receive_limit = link.receive_limit := by
  have atLimit (own : Usize) :
      Link.owe_up lm.mem (withLimit own link) item =
        (oweUpN lm.mem (withLimit 0#usize link) item >>=
          fun r => ok (limitSnd own r)) := by
    cases link
    exact oweUp_limit ..
  have native := atLimit link.receive_limit
  rw [show withLimit link.receive_limit link = link from rfl, run] at native
  obtain ⟨⟨_, _⟩, normalized, same⟩ := Library.bind_ok_inv native.symm
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
  change Link.owe_up lm.mem (withLimit limit link) item = _ ∧ _
  rw [atLimit, normalized, bind_tc_eq, Std.bind_ok]
  exact ⟨rfl, rfl⟩

theorem unbounded_receive_found_duplicate {link out : lm.State} {slot : Usize}
    (run : discovery.Link.found_duplicate lm.mem link slot = ok out) :
    discovery.Link.found_duplicate lm.mem (withLimit limit link) slot = ok (withLimit limit out) ∧
      out.receive_limit = link.receive_limit := by
  unfold discovery.Link.found_duplicate at run ⊢
  have same : (withLimit limit link).nd = link.nd := rfl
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
  obtain ⟨⟨_, told⟩, queued, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, next, run⟩ := Library.bind_ok_inv run
  obtain rfl := (Library.ok_inj run).symm
  obtain ⟨written, kept⟩ := unbounded_owe_up limit queued
  have sameDue : discovery.Link.next_due lm.mem (withLimit limit told) = discovery.Link.next_due lm.mem told := by
    cases told
    exact (nextDue_limit ..).trans (nextDue_limit ..).symm
  erw [written, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  erw [sameDue, next, Std.bind_ok]
  exact ⟨rfl, kept⟩

/-- The direct neighbour-table update used by advertisements and redirects. -/
def ReceivePolicyApplySix (lm : _root_.Link.Calls.LinkMemory) : Prop :=
  ∀ {link out : lm.State} {now : U64} {target : U128} {entry : Option nd.Entry}
    {actions : nd.Actions} {confirmed : discovery.Confirmed},
    discovery.Link.apply6 lm.mem link now target entry actions confirmed = ok out →
      discovery.Link.apply6 lm.mem (withLimit limit link) now target entry actions confirmed =
        ok (withLimit limit out) ∧ out.receive_limit = link.receive_limit

theorem unbounded_receive_apply_six : ReceivePolicyApplySix limit lm := by
  intro before after now target entry actions confirmed run
  have kept : Kept (fun link : lm.State =>
      discovery.Link.apply6 lm.mem link now target entry actions confirmed) :=
    kept_of_free
      (call := fun link => discovery.Link.apply6 lm.mem link now target entry actions confirmed)
      (callN := fun link => apply6N lm.mem link now target entry actions confirmed)
      (by rintro ⟨⟩ limit; exact apply6_limit ..)
  obtain ⟨projected, same⟩ := kept run
  exact ⟨projected limit, same⟩

theorem unbounded_receive_redirected (apply : ReceivePolicyApplySix limit lm)
    {link out : lm.State} {now : U64} {target destination : U128}
    {address : Option (Std.Array U8 6#usize)}
    (run : discovery.Link.redirected lm.mem link now target destination address = ok out) :
    discovery.Link.redirected lm.mem (withLimit limit link) now target destination address =
      ok (withLimit limit out) ∧ out.receive_limit = link.receive_limit := by
  unfold discovery.Link.redirected at run ⊢
  rw [LinkLayerState.host_does] at run ⊢
  have nd (before : lm.State) : (withLimit limit before).nd = before.nd := rfl
  rw [nd]
  iterate 2
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    rw [read, Std.bind_ok]
  obtain ⟨_, updated, run⟩ := Library.bind_ok_inv run
  obtain ⟨projected, kept⟩ := apply updated
  rw [projected, Std.bind_ok, nd]
  obtain ⟨_, destination, run⟩ := Library.bind_ok_inv run
  rw [destination, Std.bind_ok]
  obtain rfl := (Library.ok_inj run).symm
  exact ⟨rfl, kept⟩

theorem unbounded_receive_advertised (apply : ReceivePolicyApplySix limit lm)
    {link out : lm.State} {now : U64} {target : U128} {flags : Bool × Bool × Bool}
    {address : Option (Std.Array U8 6#usize)}
    (run : discovery.Link.advertised lm.mem link now target flags address = ok out) :
    discovery.Link.advertised lm.mem (withLimit limit link) now target flags address =
      ok (withLimit limit out) ∧ out.receive_limit = link.receive_limit := by
  have sameNd : (withLimit limit link).nd = link.nd := rfl
  obtain ⟨router, solicit, overrides⟩ := flags
  have update {answer : lm.State}
      (ran : (do
        let entry ← nd.Nd.entry lm.mem link.nd target
        let (entry, actions) ← nd.na_update router solicit overrides address entry
        let confirmed ← if solicit then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No
        discovery.Link.apply6 lm.mem link now target entry actions confirmed) = ok answer) :
      (do
        let entry ← nd.Nd.entry lm.mem link.nd target
        let (entry, actions) ← nd.na_update router solicit overrides address entry
        let confirmed ← if solicit then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No
        discovery.Link.apply6 lm.mem (withLimit limit link) now target entry actions confirmed) =
        ok (withLimit limit answer) ∧ answer.receive_limit = link.receive_limit := by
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
    · exact unbounded_receive_found_duplicate limit run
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
    {link out : lm.State} {now : U64} {source : Std.Array U8 6#usize} {bytes : Slice U8}
    {handled : Bool}
    (run : discovery.Link.discovery lm.mem link now source bytes = ok (handled, out)) :
    discovery.Link.discovery lm.mem (withLimit limit link) now source bytes =
      ok (handled, withLimit limit out) ∧ out.receive_limit = link.receive_limit := by
  have disabled : Link.ipv6_disabled lm.mem (withLimit limit link) = Link.ipv6_disabled lm.mem link := rfl
  have due : (withLimit limit link).due = link.due := rfl
  have mtu (before : lm.State) : (withLimit limit before).device_mtu = before.device_mtu := rfl
  have sameNd (before : lm.State) : (withLimit limit before).nd = before.nd := rfl
  have owedLen (before : lm.State) : (withLimit limit before).owed_len = before.owed_len := rfl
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
          (if now ≥ link.due then discovery.Link.timers lm.mem (withLimit limit link) now
            else ok (withLimit limit link)) = ok (withLimit limit timed) ∧
          timed.receive_limit = link.receive_limit := by
        split at tick <;> rename_i due <;> simp only [due, ↓reduceIte]
        · exact (timers_kept lm.mem now tick).imp_left (· limit)
        · obtain rfl := (Library.ok_inj tick).symm
          exact ⟨rfl, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [timeFrame.1, Std.bind_ok, sameNd, mtu, owedLen]
      rw [host_bind] at run ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
      rw [Library.bind_ok_pair] at run ⊢
      simp only [Bool.or_false, Std.bind_ok, ignores_router_solicitation] at run ⊢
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
        change lm.neighbours6Ref.as_ref timed.nd.cache = ok cache at neighbours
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
                discovery.Link.expire_anycast_owed lm.mem (withLimit limit timed) now
              else ok (withLimit limit timed)) = ok (withLimit limit settled) ∧
                settled.receive_limit = timed.receive_limit := by
            split at expired <;> rename_i pending <;> simp only [pending, ↓reduceIte]
            · exact (expire_anycast_owed_kept lm.mem now expired).imp_left (· limit)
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
            obtain ⟨projected, same⟩ := router_advertised_kept lm.mem now envelope _ accepted
            replace projected := projected limit
            beta_reduce at projected
            rw [projected, Std.bind_ok]
            exact ⟨rfl, same.trans before⟩
          case NeighborSolicitation =>
            obtain ⟨_, accepted, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            obtain ⟨projected, same⟩ := solicited_kept lm.mem now envelope _ _ accepted
            replace projected := projected limit
            beta_reduce at projected
            rw [projected, Std.bind_ok]
            exact ⟨rfl, same.trans before⟩
          case NeighborAdvertisement =>
            obtain ⟨_, accepted, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            obtain ⟨projected, same⟩ := unbounded_receive_advertised limit (unbounded_receive_apply_six limit) accepted
            rw [projected, Std.bind_ok]
            exact ⟨rfl, same.trans before⟩
          case Redirect =>
            obtain ⟨_, accepted, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            obtain ⟨projected, same⟩ := unbounded_receive_redirected limit (unbounded_receive_apply_six limit) accepted
            rw [projected, Std.bind_ok]
            exact ⟨rfl, same.trans before⟩

/-- **A frame that fits is received the same under every limit it fits.** The Link returned keeps the
limit it had. -/
theorem receive_fitting_of_run {link out : lm.State} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (fits : frame.bytes.length ≤ link.receive_limit.val) (fitsNew : frame.bytes.length ≤ limit.val)
    (run : lm.takes.arrive link now frame = ok (answer, out)) :
    lm.takes.arrive (withLimit limit link) now frame = ok (answer, withLimit limit out) ∧
      out.receive_limit = link.receive_limit :=
  receive_fitting limit
    { arp := unbounded_receive_arp_frame limit
        (fun ran => (timers_kept lm.mem _ ran).imp_left (· limit))
        (fun ran => (prune_owed_kept lm.mem _ ran).imp_left (· limit))
      discover := unbounded_receive_discovery limit }
    fits fitsNew run

/-- The same against the comparison Link, which has no limit. -/
theorem public_receive_fitting_of_run {link out : lm.State} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (fits : frame.bytes.length ≤ link.receive_limit.val)
    (run : lm.takes.arrive link now frame = ok (answer, out)) :
    lm.takes.arrive (unboundedReceive link) now frame =
      ok (answer, unboundedReceive out) ∧ out.receive_limit = link.receive_limit :=
  receive_fitting_of_run core.num.Usize.MAX fits (Nat.not_lt.mp (LinkEffect.slice_len_not_gt_max frame.bytes)) run

end LinkReceiveLimit

import IpLayer.Effect.Host.Room
import IpLayer.Lemmas.Age
import IpLayer.Lemmas.FitsPath6
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Queue.FramesOwed
import IpLayer.Lemmas.SettleDrops
import IpLayer.Top.Join.RoomMade
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.Frame

/-! # The messages owed at the head of the queue that do not fit their paths are dropped

`Host::settle_owed` on a host with any static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- `settle_owed` at `now` left the host `host`, which owes `left`: the messages `drops` went from the head, each with the rest
of its datagram. -/
structure OwedSettled (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4)
    (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (drops left : List StackBoundary.Frame) : Prop where
  run : Host.settle_owed mem s.host now = ok host
  inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } { q with owed := left }
  /-- The rules let each of them go. -/
  went : WholeDrops (outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths ·) q.owed drops left
  rest : host = { s.host with icmp := host.icmp, now := host.now }
  sameQueue : SameQueue mem [] s.host.icmp host.icmp
  owes : 0 < host.icmp.len.val ↔ LeftOwed mem s.host now
  /-- The clock goes on only with a drop. -/
  clock : drops = [] ∧ host = s.host ∨ drops ≠ [] ∧ host.now.val = max (callNow now).val s.host.now.val
  /-- The first message left fits its path, read at the time of the call. -/
  fits : (s.host.has_pmtu6 = true → now.val ≤ s.host.now.val) → ∀ f rest, left = f :: rest → FitsPath6 mem host f

/-- **`settle_owed` drops the first messages owed while they do not fit their paths.** -/
theorem RoutedInv.settles (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ host drops left, OwedSettled mem c e4 e6 r4 r6 g4 g6 s q now host drops left := by
  obtain ⟨entries, view, _⟩ := inv.pmtu
  obtain ⟨active, cut, here, unlearned⟩ := IpLayerPmtu.owed_cache6_spec mem s.host entries view
  let latest := core.cmp.impls.OrdU64.max now s.host.now
  obtain ⟨next, drops, left, fitted⟩ := drop_unfitting_loop_drops (mem := mem) (paths := active) (now := latest)
    (expiry := s.host.config.path_mtu_expiry_ms.2) (link := s.host.payload_max.2)
    (by have := inv.pmax.payload6; omega) false inv.owed
  have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split_ifs at this <;> omega
  have dropped : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := next } }
      { q with owed := left } :=
    routedInv_frame inv [.icmp] [.owed]
      (by ip_frame_same [fitted.count_eq, fitted.most_eq]) (by ip_frame_same) (by
        routed_frame_rest
        case owed => exact fitted.owes
        case icmpRoom => exact inv.icmpRoom.same fitted.toSameQueue
        case waits =>
          exact (taken_kept (fitted.drops.suffix.sublist.map _)).trans inv.waits
        case owedWire =>
          exact fun f member => inv.owedWire f (fitted.drops.suffix.subset member))
  have went : WholeDrops (outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths ·) q.owed drops left := by
    refine fitted.drops.imp fun f member ⟨whole, version, limit, ⟨destination, to_, limited⟩, over⟩ => ?_
    obtain ⟨_, again, most⟩ := owed_limit_after mem _ _ _ _ _ _ _ inv.pmtu inv.pmax least inv.agedLe _
      view _ cut latest (by rw [core.cmp.impls.OrdU64.max_val]; exact Nat.le_max_right _ _) destination
      (source6 f.bytes) (trafficClass6 f.bytes)
    cases Library.ok_inj (again.symm.trans limited)
    rw [← to_] at most
    have small := (inv.owedWire f member).1.trans inv.cfgOk.mtu_le
    unfold outgrown
    rw [Bool.and_eq_true, decide_eq_true_eq (p := _ < _)]
    exact ⟨decide_eq_true ⟨whole, version⟩, (min_lt_iff.mp (most.trans_lt over)).resolve_left (by omega)⟩
  have owes : 0 < next.len.val ↔ LeftOwed mem s.host now :=
    ⟨fun some_ => ⟨_, _, _, next, view.read, cut, fitted.front, some_⟩, fun ⟨_, _, _, _, read, cut', front, some_⟩ => by
      cases Library.ok_inj (view.read.symm.trans read)
      cases Library.ok_inj (cut.symm.trans cut')
      cases Library.ok_inj (fitted.front.symm.trans front)
      exact some_⟩
  have fits (clocked : s.host.has_pmtu6 = true → now.val ≤ s.host.now.val) :
      ∀ f rest, left = f :: rest → FitsPath6 mem s.host f := fun f rest first whole version => by
    obtain ⟨limit, ⟨destination, to_, limited⟩, within⟩ := fitted.fits f rest first whole version
    refine ⟨destination, limit, to_, ?_, within⟩
    cases learned : s.host.has_pmtu6 with
    | false => exact (unlearned learned destination latest).symm.trans limited
    | true =>
      have : latest = s.host.now := UScalar.eq_of_val_eq (by
        rw [core.cmp.impls.OrdU64.max_val]; exact max_eq_right (clocked learned))
      rw [← here destination, ← this]
      exact limited
  have ran := settle_owed_reads view.read cut fitted.front
  by_cases none_ : drops = []
  · obtain rfl := fitted.same none_
    exact ⟨s.host, drops, left, {
      run := by rw [ran]; simp [none_]
      inv := dropped, went, rest := rfl, sameQueue := .rfl, owes, clock := .inl ⟨none_, rfl⟩, fits }⟩
  · obtain ⟨eff, _, post⟩ := host_tick_val mem { s.host with icmp := next } now
    obtain rfl := post.host_eq
    have value : eff.val = max (callNow now).val s.host.now.val := by
      rw [callNow_val]; exact post.eff_val.trans (max_comm _ _)
    have below := inv.nowBelowMax
    exact ⟨{ s.host with icmp := next, now := eff }, drops, left, {
      run := by rw [ran]; simp [none_, post.run]
      inv := dropped.withNow (value ▸ le_max_right _ _) (by rw [value, callNow_val]; omega)
      went, rest := rfl, sameQueue := fitted.toSameQueue, owes, clock := .inr ⟨none_, value⟩
      fits := fun clocked f rest first => (fits clocked f rest first).same rfl fun learned =>
        UScalar.eq_of_val_eq (value.trans (max_eq_right (by have := clocked learned; rw [callNow_val]; omega))) }⟩

/-- **Room for a reply**: a full ring drops the messages at its head that no longer fit, at the host's own clock. -/
theorem RoutedInv.echo_room (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {now : U64} (clock : now = s.host.now) :
    ∃ ring drops left,
      Host.place_for_answer mem s.host now =
        ok (decide (({ q with owed := left } : Whole.State).messages < q.ring), { s.host with icmp := ring }) ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring } } { q with owed := left } ∧
      RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left
        (q.ring ≤ ({ q with owed := left } : Whole.State).messages) := by
  subst clock
  by_cases full : s.host.icmp.len >= s.host.icmp.most
  · obtain ⟨host, drops, left, settled⟩ := inv.settles s.host.now
    -- The same call, read from the state whose estimates are aged to the clock, says where the drops stop.
    obtain ⟨_, _, qa, _, aged, shape⟩ := inv.age inv.agedLe le_rfl
    obtain ⟨_, dropsA, leftA, again⟩ := aged.settles s.host.now
    cases Library.ok_inj (again.run.symm.trans settled.run)
    have paths : qa.paths = (countingAt s.host.now.val c.path_mtu_expiry_ms.2 q).paths := by
      have counts := IpLayerAge.related_later inv.pmtu
        (by simpa only [show qa.pmtu6Slots = q.pmtu6Slots by rw [shape]] using aged.pmtu) (by rw [shape]; exact inv.agedLe)
      rw [show qa.aged = s.host.now.val by rw [shape], inv.cfgEq] at counts
      rw [shape]
      unfold countingAt
      rw [counts]
    obtain rfl : leftA = left := again.inv.owed.unique settled.inv.owed
    have same : host.now = s.host.now := settled.clock.elim (congrArg (·.now) ·.2) fun late =>
      UScalar.eq_of_val_eq (late.2.trans (max_eq_right (by rw [callNow_val]; omega)))
    have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split_ifs at this <;> omega
    have fit : FirstFits (hostOf c e4 e6 g4 g6) { qa with owed := leftA } := fun f rest first six => by
        have six := of_decide_eq_true six
        obtain ⟨destination, _, to_, limited, within⟩ := again.fits (fun _ => le_rfl) f rest first six.1 six.2
        obtain ⟨_, read, most⟩ :=
            IpLayerSend.payload_max6_read mem c e4 e6 g4 g6 _ _ again.inv.pmtu again.inv.pmax least
          host.now (fun _ => by rw [same]; show qa.aged = _; rw [shape]) destination (source6 f.bytes) (trafficClass6 f.bytes)
        cases Library.ok_inj (read.symm.trans limited)
        rw [← to_] at most
        exact (within.trans_eq most).trans (min_le_right _ _)
    have rest : host = { s.host with icmp := host.icmp } := settled.rest.trans (by rw [same])
    have kept : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := host.icmp } }
        { q with owed := leftA } := rest ▸ settled.inv
    exact ⟨host.icmp, drops, leftA, by
      rw [IpEffect.place_for_answer_full full (settled.run.trans (congrArg ok rest))]; simp only [kept.room_iff], kept, {
      went := settled.went
      full := fun _ => by rw [inv.ringFrozen, inv.messages]; exact full
      stops := fun _ => fit.counting paths (by rw [shape]; rfl) }⟩
  · have free := inv.room_iff.mpr (not_le.mp full)
    exact ⟨s.host.icmp, [], q.owed, by rw [IpEffect.place_for_answer_free (not_le.mp full), decide_eq_true free], inv,
      .nil fun full => absurd free (not_lt.mpr full)⟩

end IpLayerTop

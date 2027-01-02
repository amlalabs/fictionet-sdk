import IpLayer.Lemmas.NativeOwedPacket
import IpLayer.Lemmas.Queue.Begun
import IpLayer.Lemmas.Queue.Compact
import IpLayer.Lemmas.Queue.Octets

/-! # One family of the owed messages is checked again

`Host::revalidate_owed` asks for each message where it goes now, and drops the one that goes nowhere. It returns exactly
when each of those decisions does. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerReroute

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Ring" => icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The loop of `Host::revalidate_owed` of `host`, with the queue `ring`. -/
abbrev nativeRevalidateLoop (mem : Mem) (host : HostState) (ring : Ring) (family : reasm.Version) (now : U64)
    (stop kept index : Usize) :=
  Host.revalidate_owed_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
    host.last4 host.last6 host.limit host.limit4 ring
    host.payload_max host.routes4_len host.routes6_len host.default4 host.default6 host.now host.last4_until
    host.last6_until host.routes4 host.routes6 host.want_wake host.redirect4_src
    host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
    host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6
    host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits family now stop kept index

/-- Where a frame goes now. -/
def nativeWay (mem : Mem) (host : HostState) (family : reasm.Version) (begun : Bool) (now : U64)
    (f : StackBoundary.Frame) : Option (List UInt8) :=
  (nativeObservedHop mem host family begun now f).map addrOf

/-- The decision on a frame returns. -/
def NativeDecided (mem : Mem) (host : HostState) (family : reasm.Version) (begun : Bool) (now : U64)
    (f : StackBoundary.Frame) : Prop :=
  ∃ hop, nativeOwedFrameDecision mem host family begun now f = some (ok hop)

private theorem not_ok {α β : Type} {first : Result α} {next : α → Result β} (stuck : ∀ x, first ≠ ok x) (y : β) :
    (do let x ← first; next x) ≠ ok y := fun run =>
  have ⟨x, ran, _⟩ := Library.bind_ok_inv run
  stuck x ran

/-- The loop, from message `index` on, the `kept` messages before it kept. -/
theorem native_revalidate_loop_spec {mem : Mem} (laws : MemLaws mem) (host : HostState) (family : reasm.Version)
    (now : U64) : ∀ (unread : List OwedMessage) {pre : List OwedMessage} {ring : Ring} {stop kept index : Usize},
    kept.val = pre.length → pre.length ≤ index.val → Compacts mem ring index.val stop.val pre unread →
    let left := pre ++ unread.filterMap fun m => m.rehop (nativeWay mem host family (m.gone ≠ 0) now)
    ((∀ m ∈ unread, NativeDecided mem host family (m.gone ≠ 0) now m.toFrame) ∧ ∃ queue bytes stop' kept',
      nativeRevalidateLoop mem host ring family now stop kept index =
          ok (queue, bytes, ring.count, ring.most, ring.kept, ring.limit, ring.start, ring.len, ring.tail, stop', kept') ∧
        Written mem ring.bytes bytes ∧ kept'.val = left.length ∧
        Compacts mem { ring with queue, bytes } ring.len.val stop'.val left []) ∨
    ((¬ ∀ m ∈ unread, NativeDecided mem host family (m.gone ≠ 0) now m.toFrame) ∧
      ∀ out, nativeRevalidateLoop mem host ring family now stop kept index ≠ ok out) := by
  intro unread
  induction unread with
  | nil =>
    intro pre ring stop kept index length _ loop
    have all := loop.all
    simp only [List.length_nil, Nat.add_zero] at all
    exact .inl ⟨by simp, ring.queue, ring.bytes, stop, kept,
      by rw [nativeRevalidateLoop, Host.revalidate_owed_loop, ite_eq_right (by scalar_tac)], .rfl, by simpa using length,
      by simpa [← all] using loop⟩
  | cons m unread more =>
    intro pre ring stop kept index length behind loop
    have all := loop.all
    have room := loop.len_le
    simp only [List.length_cons] at all
    obtain ⟨_, _, source, r, from_, fromAt, entry⟩ := loop.next rfl
    obtain ⟨index', step, value⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have value : index'.val = index.val + 1 := value
    have decision := native_revalidated_owed_slot_decision (host := { host with icmp := ring }) rfl entry family now
    have begun : (r.gone != 0#usize) = decide (m.gone ≠ 0) := by
      rw [entry.message]
      exact Bool.eq_iff_iff.mpr (.trans (by simp [messageAt, UScalar.eq_equiv]) decide_eq_true_iff.symm)
    rw [begun] at decision
    rw [nativeRevalidateLoop, Host.revalidate_owed_loop, ite_eq_left (show index < ring.len by scalar_tac)]
    simp only [from_, bind_ok, entry.queue, entry.read]
    by_cases decides : NativeDecided mem host family (m.gone ≠ 0) now m.toFrame
    · obtain ⟨chosen, decided⟩ := decides
      have ran := Option.some.inj (decision.symm.trans decided)
      have way : nativeWay mem host family (m.gone ≠ 0) now m.toFrame = chosen.map addrOf := by
        rw [nativeWay, nativeObservedHop_eq decided]
      simp only [List.forall_mem_cons, show NativeDecided mem host family (m.gone ≠ 0) now m.toFrame from ⟨_, decided⟩, true_and,
          ran, bind_ok, List.filterMap_cons, OwedMessage.rehop, way]
      cases chosen with
      | none =>
        simp only [step, bind_ok, Option.map_none]
        exact more length (by omega) (value ▸ loop.skip)
      | some hop =>
        obtain ⟨target, to_, toAt⟩ := place_spec mem ring kept loop.start_lt (by omega) loop.count_twice
        have sound := (nativeObservedHop_oneWay mem host family (m.gone ≠ 0) now).sound (loop.sound m (by simp))
          (next := { m with nextHop := addrOf hop }) (by
            show Option.map _ (nativeWay mem host family (m.gone ≠ 0) now m.toFrame) = _
            rw [way]; rfl)
        obtain ⟨end_, queue, bytes, moved, written, loop'⟩ := loop.move laws fromAt (length ▸ toAt) rfl
        obtain ⟨queue', write, loop'⟩ := loop'.hop laws (length ▸ toAt) sound
        obtain ⟨kept₁, add, keptIs⟩ := ok_of_spec (Usize.add_spec (x := kept) (y := 1#usize) (by scalar_tac))
        have keptIs : kept₁.val = kept.val + 1 := keptIs
        have rest := more (pre := pre ++ [{ m with nextHop := addrOf hop }]) (kept := kept₁) (index := index')
          (by simp; omega) (by simp; omega) (value ▸ loop')
        obtain ⟨⟨arena, back⟩, writable, write⟩ := Library.bind_ok_inv write
        obtain ⟨⟨stored, put⟩, positioned, write⟩ := Library.bind_ok_inv write
        simp only [uncurry_apply_pair, ok.injEq] at write
        simp only [to_, moved, writable, positioned, add, step, bind_ok, uncurry_apply_pair, write, Option.map_some]
        simp only [List.append_assoc, List.singleton_append, OwedMessage.rehop] at rest
        exact rest.imp_left fun ⟨decided, _, _, _, _, run, same, last⟩ => ⟨decided, _, _, _, _, run, written.trans same, last⟩
    · refine .inr ⟨fun all => decides (all m (by simp)), not_ok fun chosen ran => decides ⟨chosen, by rw [decision, ran]⟩⟩

/-- What the check of one family leaves of the frames owed. -/
structure NativeRevalidated (mem : Mem) (host : HostState) (family : reasm.Version) (now : U64)
    (frames : List StackBoundary.Frame) (after : HostState) : Prop extends SameQueue mem [] host.icmp after.icmp where
  frame : after = { host with icmp := after.icmp }
  start_eq : after.icmp.start = host.icmp.start
  owes : Owes mem after.icmp (IpLayerTop.recheckAll (fun begun packet =>
    (nativeObservedHop mem host family begun now packet).map fun hop => { packet with nextHop := addrOf hop }) frames)

/-- `Host::revalidate_owed` returns when each decision does, and owes the frames that still go somewhere. -/
theorem native_revalidate_owed_decides (mem : Mem) (laws : MemLaws mem) (host : HostState) (now : U64)
    (family : reasm.Version) {frames : List StackBoundary.Frame} (owed : Owes mem host.icmp frames) :
    let clock := core.cmp.impls.OrdU64.max now host.now
    ((∀ begun, ∀ f ∈ frames, NativeDecided mem host family begun clock f) → ∃ after,
        Host.revalidate_owed mem host now family = ok after) ∧
    ∀ after, Host.revalidate_owed mem host now family = ok after → NativeRevalidated mem host family clock frames after := by
  intro clock
  obtain ⟨held, holds, rfl⟩ := owed
  have each (decided : ∀ begun, ∀ f ∈ held.flatMap OwedMessage.frames, NativeDecided mem host family begun clock f) :
      ∀ m ∈ held, NativeDecided mem host family (m.gone ≠ 0) clock m.toFrame := fun m there => by
    have first : m.first ∈ m.frames := by rw [OwedMessage.frames_cons]; simp
    unfold NativeDecided
    rw [← OwedMessage.frames_same (fun m cut => nativeOwedFrameDecision_fragment mem host family _ clock cut)
      (holds.sound m there) _ first]
    exact decided _ _ (List.mem_flatMap.mpr ⟨m, there, first⟩)
  obtain ⟨_, _, front, slices⟩ := holds.slices
  obtain ⟨head, first, at_⟩ := head_spec holds slices
  unfold Host.revalidate_owed
  simp only [lift, first, bind_ok]
  rcases native_revalidate_loop_spec laws host family clock held (pre := []) (stop := head) (kept := 0#usize) (index := 0#usize) rfl
      (Nat.le_refl 0) (at_ ▸ holds.compacts slices) with
    ⟨-, queue, bytes, stop, kept, run, written, last, loop⟩ | ⟨stuck, run⟩
  · obtain ⟨len, tail, keeps, holds'⟩ := loop.keep last rfl
    simp only [nativeRevalidateLoop, clock] at run
    rw [run]
    simp only [bind_ok, uncurry_apply_pair]
    rw [show icmp.Icmp.keep mem _ kept stop = _ from keeps]
    simp only [bind_ok]
    refine ⟨fun _ => ⟨_, rfl⟩, ?_⟩
    intro after run
    obtain rfl := Library.ok_inj run
    exact ⟨⟨rfl, rfl, rfl, rfl, written.later⟩, rfl, rfl, _, holds', .trans (by simp only [Option.map_map, Function.comp_def])
      (OwedMessage.rehop_owed (fun begun => nativeObservedHop_oneWay mem host family begun clock) holds.sound holds.begun)⟩
  · exact ⟨fun decided => absurd (each decided) stuck, fun after ran => absurd ran (not_ok run after)⟩

theorem native_revalidate_owed_of_run {mem : Mem} (laws : MemLaws mem) {host after : HostState} {now : U64}
    {family : reasm.Version} {frames : List StackBoundary.Frame} (owed : Owes mem host.icmp frames)
    (run : Host.revalidate_owed mem host now family = ok after) :
    NativeRevalidated mem host family (core.cmp.impls.OrdU64.max now host.now) frames after :=
  (native_revalidate_owed_decides mem laws host now family owed).2 after run

end IpLayerDropTo

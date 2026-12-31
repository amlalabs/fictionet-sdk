import IpLayer.Lemmas.NativeOwedPacket
import IpLayer.Lemmas.Queue.Begun
import IpLayer.Lemmas.Queue.Compact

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
    (kept index : Usize) :=
  Host.revalidate_owed_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
    host.last4 host.last6 host.limit host.limit4 ring
    host.payload_max host.routes4_len host.routes6_len host.default4 host.default6 host.now host.last4_until
    host.last6_until host.routes4 host.routes6 host.want_wake host.redirect4_src
    host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
    host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6
    host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits family now kept index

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
theorem native_revalidate_loop_spec (mem : Mem) (laws : MemLaws mem) (host : HostState) (family : reasm.Version)
    (now : U64)
    (ring : Ring) (pre unread : List OwedMessage) (kept index : Usize) (length : kept.val = pre.length)
    (part : Part mem ring index.val pre unread) (twice : ring.count.val + ring.count.val ≤ Usize.max) :
    ((∀ m ∈ unread, NativeDecided mem host family (m.gone ≠ 0) now m.toFrame) ∧ ∃ queue bytes len,
      nativeRevalidateLoop mem host ring family now kept index =
          ok (queue, bytes, ring.count, ring.most, ring.size, ring.start, len) ∧
      Holds mem { ring with queue := queue, bytes := bytes, len := len }
        (pre ++ unread.filterMap fun m => m.rehop (nativeWay mem host family (m.gone ≠ 0) now))) ∨
    ((¬ ∀ m ∈ unread, NativeDecided mem host family (m.gone ≠ 0) now m.toFrame) ∧
      ∀ out, nativeRevalidateLoop mem host ring family now kept index ≠ ok out) := by
  have before := part.pre_le
  have last := part.cursor_end
  have room := part.len_le
  induction unread generalizing ring pre kept index with
  | nil =>
    have over : ¬ index < ring.len := by simp only [List.length_nil] at last; scalar_tac
    refine .inl ⟨by simp, ring.queue, ring.bytes, kept, ?_, by simpa using part.done length⟩
    rw [nativeRevalidateLoop, Host.revalidate_owed_loop]
    simp only [over, ↓reduceIte]
  | cons m unread ih =>
    simp only [List.length_cons] at last
    have inside : index < ring.len := by scalar_tac
    obtain ⟨ms, bs, place, r, next⟩ := part.next twice
    obtain ⟨index', step, value⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have value : index'.val = index.val + 1 := value
    have decision := native_revalidated_owed_slot_decision mem host { host with icmp := ring } rfl family now ms bs
      next.queue next.bytes next.message_room next.byte_room
      part.arena_bound place next.inside r next.stored next.fits
    have begun : (r.gone != 0#usize) = decide (m.gone ≠ 0) := by
      rw [next.message]
      exact Bool.eq_iff_iff.mpr (.trans (by simp [messageAt, UScalar.eq_equiv]) decide_eq_true_iff.symm)
    rw [show frameAt r bs ring.size.val place.val = m.toFrame by rw [next.message]; rfl, begun] at decision
    rw [nativeRevalidateLoop, Host.revalidate_owed_loop]
    simp only [inside, ↓reduceIte, next.run, bind_ok, next.queue, next.read]
    by_cases decides : NativeDecided mem host family (m.gone ≠ 0) now m.toFrame
    · obtain ⟨chosen, decided⟩ := decides
      have ran := Option.some.inj (decision.symm.trans decided)
      have way : nativeWay mem host family (m.gone ≠ 0) now m.toFrame = chosen.map addrOf := by
        rw [nativeWay, nativeObservedHop_eq decided]
      simp only [List.forall_mem_cons, show NativeDecided mem host family (m.gone ≠ 0) now m.toFrame from ⟨_, decided⟩, true_and,
          ran,
        bind_ok, List.filterMap_cons, OwedMessage.rehop, way]
      cases chosen with
      | none =>
        simp only [step, bind_ok, Option.map_none]
        exact ih ring pre kept index' length (value ▸ part.skip) twice (by omega) (by omega) room
      | some hop =>
        obtain ⟨target, targetRun, at_⟩ := place_spec mem ring kept part.start_lt (by omega) twice
        have sound := (nativeObservedHop_oneWay mem host family (m.gone ≠ 0) now).sound (part.sound m (by simp))
          (next := { m with nextHop := addrOf hop }) (by
            show Option.map _ (nativeWay mem host family (m.gone ≠ 0) now m.toFrame) = _
            rw [way]; rfl)
        obtain ⟨moved, octets, move, part⟩ :=
          compact_front_spec mem laws ring pre m unread kept index place target length part next.at_ at_
        obtain ⟨queue, write, part⟩ :=
            part_write_last_hop_spec mem laws _ _ pre m unread part target (length ▸ at_) hop sound
        obtain ⟨kept', more, count⟩ := ok_of_spec (Usize.add_spec (x := kept) (y := 1#usize) (by scalar_tac))
        have count : kept'.val = kept.val + 1 := count
        have rest := ih { ring with queue := queue, bytes := octets }
            (pre ++ [{ m with nextHop := addrOf hop }]) kept' index'
          (by simp; omega) (value ▸ part) twice (by simp; omega) (by show index'.val + _ = ring.len.val; omega) room
        obtain ⟨⟨arena, back⟩, writable, write⟩ := Library.bind_ok_inv write
        obtain ⟨⟨stored, put⟩, positioned, write⟩ := Library.bind_ok_inv write
        simp only [uncurry_apply_pair, ok.injEq] at write
        simp only [targetRun, move, writable, positioned, more, step, bind_ok, uncurry_apply_pair, write,
            Option.map_some]
        simpa only [List.append_assoc, List.singleton_append, OwedMessage.rehop] using rest
    · refine .inr ⟨fun all => decides (all m (by simp)), not_ok fun chosen ran => decides ⟨chosen, by rw [decision, ran]⟩⟩

/-- What the check of one family leaves of the frames owed. -/
structure NativeRevalidated (mem : Mem) (host : HostState) (family : reasm.Version) (now : U64)
    (frames : List StackBoundary.Frame) (after : HostState) : Prop where
  frame : after = { host with icmp := after.icmp }
  count_eq : after.icmp.count = host.icmp.count
  most_eq : after.icmp.most = host.icmp.most
  size_eq : after.icmp.size = host.icmp.size
  start_eq : after.icmp.start = host.icmp.start
  owes : Owes mem after.icmp (IpLayerTop.recheckAll (fun begun packet =>
    (nativeObservedHop mem host family begun now packet).map fun hop => { packet with nextHop := addrOf hop }) frames)

/-- `Host::revalidate_owed` returns when each decision does, and owes the frames that still go somewhere. -/
theorem native_revalidate_owed_decides (mem : Mem) (laws : MemLaws mem) (host : HostState) (now : U64)
    (family : reasm.Version) {frames : List StackBoundary.Frame} (owed : Owes mem host.icmp frames)
    (twice : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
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
  unfold Host.revalidate_owed
  simp only [lift, bind_ok]
  rcases native_revalidate_loop_spec mem laws host family clock host.icmp [] held 0#usize 0#usize rfl holds.part twice with
    ⟨-, queue, bytes, len, loop, kept⟩ | ⟨stuck, loop⟩
  · simp only [nativeRevalidateLoop, clock] at loop
    rw [loop]
    simp only [bind_ok, uncurry_apply_pair]
    refine ⟨fun _ => ⟨_, rfl⟩, ?_⟩
    intro after run
    obtain rfl := Library.ok_inj run
    exact ⟨rfl, rfl, rfl, rfl, rfl, _, kept, .trans (by simp only [Option.map_map, Function.comp_def])
      (OwedMessage.rehop_owed (fun begun => nativeObservedHop_oneWay mem host family begun clock) holds.sound holds.begun)⟩
  · exact ⟨fun decided => absurd (each decided) stuck, fun after run => absurd run (not_ok loop after)⟩

theorem native_revalidate_owed_of_run {mem : Mem} (laws : MemLaws mem) {host after : HostState} {now : U64}
    {family : reasm.Version} {frames : List StackBoundary.Frame} (owed : Owes mem host.icmp frames)
    (twice : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) (run : Host.revalidate_owed mem host now family = ok after) :
    NativeRevalidated mem host family (core.cmp.impls.OrdU64.max now host.now) frames after :=
  (native_revalidate_owed_decides mem laws host now family owed twice).2 after run

end IpLayerDropTo

import IpLayer.Lemmas.Queue.Compact
import IpLayer.Lemmas.Queue.Rehop
import FictionetLayerIp.Groups.icmp_Icmp_drop_to_loop
import AddressOctets

/-! # `Icmp::drop_to`: the owed messages to a next hop the link could not resolve are dropped -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A frame the drop keeps: its next hop is not `hop`. -/
def Keep (hop : fictionet_core.addresses.Address) (f : StackBoundary.Frame) : Bool :=
  decide (f.nextHop ≠ addrOf hop)

theorem wire_inj {a b : List U8} (h : wire a = wire b) : a = b := by
  unfold wire at h
  refine (List.map_injective_iff.mpr ?_) h
  intro x y hxy
  have hb : x.bv = y.bv := by
    have := congrArg UInt8.toBitVec hxy
    simpa using this
  exact (UScalar.eq_equiv_bv_eq x y).mpr hb

/-- `same_hop` decides whether the two next hops are the same address. -/
theorem same_hop_spec (a b : fictionet_core.addresses.Address) :
    icmp.same_hop a b = ok (decide (addrOf a = addrOf b)) := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      unfold icmp.same_hop
      simp only [lift, bind_ok, addrOf]
      congr 1
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · intro h
        rw [AddressOctets.u32_from_be_bytes_inj x y h]
      · intro h
        have hv : x.val = y.val := wire_inj h
        have hxy : x = y := (Std.Array.eq_iff x y).mpr hv
        rw [hxy]
    | V6 y =>
      unfold icmp.same_hop
      simp only [addrOf]
      congr 1
      symm
      apply decide_eq_false
      intro h
      have := congrArg List.length h
      simp at this
  | V6 x =>
    cases b with
    | V4 y =>
      unfold icmp.same_hop
      simp only [addrOf]
      congr 1
      symm
      apply decide_eq_false
      intro h
      have := congrArg List.length h
      simp at this
    | V6 y =>
      unfold icmp.same_hop
      simp only [lift, bind_ok, addrOf]
      congr 1
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · intro h
        rw [AddressOctets.u128_from_be_bytes_inj x y h]
      · intro h
        have hv : x.val = y.val := wire_inj h
        have hxy : x = y := (Std.Array.eq_iff x y).mpr hv
        rw [hxy]

/-- The loop of `Icmp::drop_to`, from message `i` on, the `kept` messages before it kept. -/
theorem drop_to_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (hop : fictionet_core.addresses.Address) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pre post : List OwedMessage)
    (kept i : Usize) (length : kept.val = pre.length) (part : Part mem q i.val pre post)
    (twice : q.count.val + q.count.val ≤ Usize.max) :
    ∃ queue bytes len, icmp.Icmp.drop_to_loop mem q hop kept i = ok (queue, bytes, q.count, q.most, q.size, q.start, len) ∧
      Holds mem { q with queue := queue, bytes := bytes, len := len }
        (pre ++ post.filter fun m => Keep hop m.toFrame) := by
  have before := part.pre_le
  have last := part.cursor_end
  have room := part.len_le
  induction post generalizing q pre kept i with
  | nil =>
    have over : ¬ i < q.len := by simp only [List.length_nil] at last; scalar_tac
    refine ⟨q.queue, q.bytes, kept, ?_, by simpa using part.done length⟩
    rw [icmp.Icmp.drop_to_loop]
    simp only [over, ↓reduceIte]
  | cons m post ih =>
    simp only [List.length_cons] at last
    have inside : i < q.len := by scalar_tac
    obtain ⟨ms, bs, place, r, next⟩ := part.next twice
    obtain ⟨i', step, value⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have value : i'.val = i.val + 1 := value
    have same : m.nextHop = addrOf r.hop := by rw [next.message]; rfl
    by_cases drop : addrOf r.hop = addrOf hop
    · obtain ⟨queue, bytes, len, run, holds⟩ := ih q pre kept i' length (value ▸ part.skip) twice (by omega) (by omega) room
      refine ⟨queue, bytes, len, ?_, by simpa [List.filter_cons, Keep, same, drop] using holds⟩
      rw [icmp.Icmp.drop_to_loop]
      simp only [inside, ↓reduceIte, next.run, bind_ok, next.queue, next.read, same_hop_spec, drop, decide_true, step,
        uncurry_apply_pair, run]
    · obtain ⟨target, targetRun, at_⟩ := place_spec mem q kept part.start_lt (by omega) twice
      obtain ⟨moved, octets, move, part⟩ :=
        compact_front_spec mem laws q pre m post kept i place target length part next.at_ at_
      obtain ⟨kept', more, count⟩ := ok_of_spec (Usize.add_spec (x := kept) (y := 1#usize) (by scalar_tac))
      have count : kept'.val = kept.val + 1 := count
      obtain ⟨queue, bytes, len, run, holds⟩ := ih { q with queue := moved, bytes := octets } (pre ++ [m]) kept' i'
        (by simp; omega) (value ▸ part) twice (by simp; omega) (by show i'.val + _ = q.len.val; omega) room
      refine ⟨queue, bytes, len, ?_, by simpa [List.filter_cons, Keep, same, drop] using holds⟩
      rw [icmp.Icmp.drop_to_loop]
      simp only [inside, ↓reduceIte, next.run, bind_ok, next.queue, next.read, same_hop_spec, drop, decide_false,
        Bool.false_eq_true, targetRun, move, more, step, uncurry_apply_pair, run]

/-- What `Icmp::drop_to hop` leaves: the ring `q'` with the same `count` and `size` owes the
frames whose next hop is not `hop`. -/
structure DropToPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : icmp.Icmp.drop_to mem q hop = ok q'
  count_eq : q'.count = q.count
  most_eq : q'.most = q.most
  size_eq : q'.size = q.size
  owes : Owes mem q' (fs.filter (Keep hop))

/-- `Icmp::drop_to hop`: the ring owes the frames whose next hop is not `hop`, in the same order,
in the same places' arenas. -/
theorem drop_to_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (hO : Owes mem q fs)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6, DropToPost mem q fs hop q' := by
  obtain ⟨held, holds, rfl⟩ := hO
  obtain ⟨queue, bytes, len, loop, kept⟩ :=
    drop_to_loop_spec mem ml hop q [] held 0#usize 0#usize rfl holds.part hadd
  refine ⟨{ q with queue := queue, bytes := bytes, len := len },
      { run := ?_, count_eq := rfl, most_eq := rfl, size_eq := rfl,
        owes := ⟨_, kept, OwedMessage.frames_filter (fun _ _ => rfl) holds.sound⟩ }⟩
  unfold icmp.Icmp.drop_to
  rw [loop]
  simp only [bind_ok, uncurry_apply_pair]

end IpLayerDropTo

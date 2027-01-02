import IpLayer.Lemmas.Queue.Compact
import IpLayer.Lemmas.Queue.Octets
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

/-- The loop of `Icmp::drop_to`, from message `i` on. -/
theorem drop_to_loop_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    (hop : fictionet_core.addresses.Address) : ∀ (rest : List OwedMessage) {kept : List OwedMessage}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {stop count i : Usize}, count.val = kept.length → kept.length ≤ i.val →
    Compacts mem q i.val stop.val kept rest → ∃ queue bytes stop' count',
      icmp.Icmp.drop_to_loop mem q hop stop count i =
          ok (queue, bytes, q.count, q.most, q.kept, q.limit, q.start, q.len, q.tail, stop', count') ∧ Written mem q.bytes bytes ∧
        count'.val = (kept ++ rest.filter fun m => Keep hop m.toFrame).length ∧
        Compacts mem { q with queue, bytes } q.len.val stop'.val (kept ++ rest.filter fun m => Keep hop m.toFrame) [] := by
  intro rest
  induction rest with
  | nil =>
    intro kept q stop count i length _ loop
    have all := loop.all
    simp only [List.length_nil, Nat.add_zero] at all
    exact ⟨q.queue, q.bytes, stop, count, by rw [icmp.Icmp.drop_to_loop, ite_eq_right (by scalar_tac)], .rfl, by simpa using length,
      by simpa [← all] using loop⟩
  | cons m rest more =>
    intro kept q stop count i length behind loop
    have all := loop.all
    have room := loop.len_le
    simp only [List.length_cons] at all
    obtain ⟨_, _, source, r, from_, fromAt, entry⟩ := loop.next rfl
    obtain ⟨i', step, value⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have value : i'.val = i.val + 1 := value
    have same : m.nextHop = addrOf r.hop := by rw [entry.message]; rfl
    rw [icmp.Icmp.drop_to_loop, ite_eq_left (show i < q.len by scalar_tac)]
    by_cases drop : addrOf r.hop = addrOf hop
    · obtain ⟨queue, bytes, stop', count', run, written, last, loop'⟩ := more length (by omega) (value ▸ loop.skip)
      refine ⟨queue, bytes, stop', count', ?_, written, by simpa [List.filter_cons, Keep, same, drop] using last,
        by simpa [List.filter_cons, Keep, same, drop] using loop'⟩
      simp only [from_, bind_ok, entry.queue, entry.read, same_hop_spec, drop, decide_true, ↓reduceIte, step, uncurry_apply_pair, run]
    · obtain ⟨target, to_, toAt⟩ := place_spec mem q count loop.start_lt (by omega) loop.count_twice
      obtain ⟨end_, queue, bytes, moved, written, loop'⟩ := loop.move laws fromAt (length ▸ toAt) rfl
      obtain ⟨count₁, add, countIs⟩ := ok_of_spec (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
      have countIs : count₁.val = count.val + 1 := countIs
      obtain ⟨queue', bytes', stop', count', run, written', last, loop'⟩ := more (kept := kept ++ [m]) (count := count₁) (i := i')
        (by simp; omega) (by simp; omega) (value ▸ loop')
      refine ⟨queue', bytes', stop', count', ?_, written.trans written', by simpa [List.filter_cons, Keep, same, drop] using last,
        by simpa [List.filter_cons, Keep, same, drop] using loop'⟩
      simp only [from_, bind_ok, entry.queue, entry.read, same_hop_spec, drop, decide_false, Bool.false_eq_true, ↓reduceIte, to_,
        moved, add, step, uncurry_apply_pair, run]

/-- What `Icmp::drop_to hop` leaves: the ring `q'` owes the frames whose next hop is not `hop`. -/
structure DropToPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop extends SameQueue mem [] q q' where
  run : icmp.Icmp.drop_to mem q hop = ok q'
  owes : Owes mem q' (fs.filter (Keep hop))

/-- `Icmp::drop_to hop`: the ring owes the frames whose next hop is not `hop`, in the same order. -/
theorem drop_to_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (hO : Owes mem q fs) :
    ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6, DropToPost mem q fs hop q' := by
  obtain ⟨held, holds, rfl⟩ := hO
  obtain ⟨_, _, front, slices⟩ := holds.slices
  obtain ⟨head, first, at_⟩ := head_spec holds slices
  obtain ⟨queue, bytes, stop, count, run, written, last, loop⟩ := drop_to_loop_spec ml hop held (kept := []) (stop := head)
    (count := 0#usize) (i := 0#usize) rfl (Nat.le_refl 0) (at_ ▸ holds.compacts slices)
  obtain ⟨len, tail, keeps, holds'⟩ := loop.keep last rfl
  refine ⟨{ q with queue, bytes, len, tail }, ⟨rfl, rfl, rfl, rfl, written.later⟩, ?_, _, holds', OwedMessage.frames_filter (fun _ _ => rfl) holds.sound⟩
  simp only [icmp.Icmp.drop_to, first, bind_ok, run, uncurry_apply_pair]
  exact keeps

end IpLayerDropTo

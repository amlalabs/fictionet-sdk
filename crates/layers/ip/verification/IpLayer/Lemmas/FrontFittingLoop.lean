import Ipv6Write
import IpLayer.Effect.PathPayload6
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Lemmas.SpecFields.HostStep

/-! # The loop that drops the messages owed that are too long for their paths (`Icmp::front_fitting`)

`front_fitting_loop_drops` reads the loop on a ring alone, with no invariant of the host. `drops_run`: the drops are
events, one for each message. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV6

theorem slice_natBytes16 (P : List UInt8) (a : Nat) (h : a + 16 ≤ P.length) :
    slice P a 16 = natBytes 16 (beNat P a 16) := by
  have hl : (slice P a 16).length = 16 := by simp [slice]; omega
  have hbe : beNat (slice P a 16) 0 16 = beNat P a 16 := by
    unfold beNat
    apply List.foldl_ext
    intro acc k hk
    have hk' := List.mem_range.mp hk
    have hb : byteAt (slice P a 16) k = byteAt P (a + k) := by
      unfold byteAt slice
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [Nat.zero_add, hb]
  rw [← hbe]
  exact (beNat_of_wire_length (slice P a 16) 16 hl).symm

theorem source6_eq (P : List UInt8) (h : 40 ≤ P.length) :
    source6 P = natBytes 16 (v6Src P) :=
  slice_natBytes16 P 8 (by omega)

theorem destination6_eq (P : List UInt8) (h : 40 ≤ P.length) :
    destination6 P = natBytes 16 (v6Dst P) :=
  slice_natBytes16 P 24 (by omega)

end IpLayerV6

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {paths : Slice Pmtu6} {link : U32} {now expiry : U64}

/-- A step from `q0` to `q1` followed by a run from `q1` is a run from `q0`. -/
theorem runs_cons {α β : Type} {S : α → β → α → Prop} {q0 q1 q2 : α} {e : β} {es : List β}
    (h1 : S q0 e q1) (h2 : Machines.Rfc.Runs (· = q1) S es q2) :
    Machines.Rfc.Runs (· = q0) S (e :: es) q2 := by
  induction h2 with
  | nil h =>
    subst h
    have h0 : Machines.Rfc.Runs (· = q0) S [] q0 := .nil rfl
    simpa using Machines.Rfc.Runs.snoc h0 h1
  | snoc _ hstep ih => exact .snoc ih hstep

/-- `limit` is what `path_payload6` gives the path of the packet `f`. -/
def LimitOf6 (paths : Slice Pmtu6) (link : U32) (now expiry : U64) (f : StackBoundary.Frame) (limit : U32) : Prop :=
  ∃ destination, destination6 f.bytes = natBytes 16 destination.val ∧
    path_payload6 paths link destination now expiry = ok limit

/-- What the loop answers on the ring `ring` that owes `owed`: it drops the messages `gone`, each an IPv6 packet too
long for its path. The first of those left, if it is one, fits. -/
structure FrontFitted (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths : Slice Pmtu6) (link : U32)
    (now expiry : U64) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owed : List StackBoundary.Frame)
    (head : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
    (next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (gone left : List StackBoundary.Frame) : Prop where
  run : icmp.Icmp.front_fitting_loop mem ring paths link now expiry =
    ok (head, next.queue, next.bytes, next.count, next.size, next.start, next.len)
  owes : Owes mem next left
  parts : owed = gone ++ left
  long : ∀ f ∈ gone, 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6 ∧
    ∃ limit, LimitOf6 paths link now expiry f limit ∧ limit.val + 40 < f.bytes.length
  fits : ∀ f rest, left = f :: rest → 40 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 6 →
    ∃ limit, LimitOf6 paths link now expiry f limit ∧ f.bytes.length ≤ limit.val + 40
  count : next.count = ring.count
  size : next.size = ring.size
  same : gone = [] → next = ring

theorem front_fitting_loop_drops (small : link.val ≤ 65535) :
    ∀ (owed : List StackBoundary.Frame) {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}, Owes mem ring owed →
      ∃ head next gone left, FrontFitted mem paths link now expiry ring owed head next gone left
  | [], ring, owes => by
    have none_ : ¬ ring.len > 0#usize := by have := owes.frames_len; simp at this; scalar_tac
    exact ⟨none, ring, [], [], {
      run := by rw [icmp.Icmp.front_fitting_loop]; simp only [none_, ↓reduceIte]
      owes, parts := rfl, long := by simp, fits := nofun, count := rfl, size := rfl, same := fun _ => rfl }⟩
  | f :: rest, ring, owes => by
    have some_ : ring.len > 0#usize := by have := owes.frames_len; simp at this; scalar_tac
    obtain ⟨bytes, first, wired⟩ := first_bytes_spec mem ring f rest owes
    have size : bytes.length = f.bytes.length := by rw [← wired, wire_length]
    obtain ⟨header, fixed, read⟩ := ok_of_spec
      (Ipv6Write.ipv6_fixed_read ⟨fun _ => false, fun _ => true, fun _ => 0⟩ bytes)
    change List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) bytes.val = f.bytes at wired
    rw [wired] at read
    obtain ⟨head, front, -, -⟩ := front_spec mem ring _ owes
    have keeps : icmp.Icmp.front_fitting_loop mem ring paths link now expiry =
          ok (head, ring.queue, ring.bytes, ring.count, ring.size, ring.start, ring.len) →
        (40 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 6 →
          ∃ limit, LimitOf6 paths link now expiry f limit ∧ f.bytes.length ≤ limit.val + 40) →
        ∃ head next gone left, FrontFitted mem paths link now expiry ring (f :: rest) head next gone left :=
      fun run fits => ⟨head, ring, [], f :: rest, {
        run, owes, parts := rfl, long := by simp, fits := by rintro _ _ ⟨⟩; exact fits, count := rfl, size := rfl
        same := fun _ => rfl }⟩
    cases header with
    | none =>
      refine keeps (by rw [icmp.Icmp.front_fitting_loop]; simp only [some_, ↓reduceIte, first, bind_ok, fixed, front])
        fun whole version => ?_
      rcases read with ⟨short, -⟩ | ⟨-, bad⟩
      · omega
      · exact absurd version bad.2
    | some header =>
      obtain ⟨whole, version, -, -, -, -, to_⟩ := read
      obtain ⟨limit, limited, value⟩ := IpLayerPmtu.path_payload6_spec paths link header.destination now expiry
      have below : limit.val ≤ link.val := by rw [value]; split_ifs <;> omega
      have cast : (UScalar.cast .Usize limit : Usize).val = limit.val := U32.cast_Usize_val_eq limit
      obtain ⟨most, sum, total⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize limit) (y := 40#usize)
        (by rw [cast]; scalar_tac))
      have total : most.val = limit.val + 40 := by rw [total, cast]; rfl
      have named : LimitOf6 paths link now expiry f limit :=
        ⟨header.destination, by rw [IpLayerV6.destination6_eq _ whole, to_], limited⟩
      have body : icmp.Icmp.front_fitting_loop mem ring paths link now expiry =
          if Slice.len bytes <= most then
            ok (head, ring.queue, ring.bytes, ring.count, ring.size, ring.start, ring.len)
          else (do
            let next ← icmp.Icmp.pop mem ring
            icmp.Icmp.front_fitting_loop mem next paths link now expiry) := by
        rw [icmp.Icmp.front_fitting_loop]
        simp only [some_, ↓reduceIte, first, bind_ok, fixed, limited, lift, sum, decide_eq_true_eq, front]
      have length : (Slice.len bytes).val = f.bytes.length := by rw [Slice.len_val]; exact size
      by_cases long : Slice.len bytes <= most
      · exact keeps (by rw [body, ite_eq_left long]) fun _ _ => ⟨limit, named, by
          have : (Slice.len bytes).val ≤ most.val := long
          omega⟩
      · obtain ⟨popped, post⟩ := pop_spec mem ring f rest owes
        obtain ⟨head, next, gone, left, fitted⟩ := front_fitting_loop_drops small rest post.owes
        exact ⟨head, next, f :: gone, left, {
          run := by rw [body, ite_eq_right long, post.run, bind_ok]; exact fitted.run
          owes := fitted.owes, parts := by rw [fitted.parts]; rfl
          long := List.forall_mem_cons.mpr ⟨⟨whole, version, limit, named, by
            have : ¬ (Slice.len bytes).val ≤ most.val := long
            omega⟩, fitted.long⟩
          fits := fitted.fits, count := fitted.count.trans post.count_eq, size := fitted.size.trans post.size_eq
          same := nofun }⟩

/-- The messages `gone` at the head of the queue go one by one, each with its event. `at_` is the state that owes a
list of messages. -/
theorem drops_run {α β : Type} {S : α → β → α → Prop} (at_ : List StackBoundary.Frame → α)
    (event : StackBoundary.Frame → β) (left : List StackBoundary.Frame) :
    ∀ gone, (∀ f ∈ gone, ∀ rest, S (at_ (f :: rest)) (event f) (at_ rest)) →
      Machines.Rfc.Runs (· = at_ (gone ++ left)) S (gone.map event) (at_ left)
  | [], _ => .nil rfl
  | f :: gone, step => runs_cons (step f List.mem_cons_self _)
      (drops_run at_ event left gone fun g member => step g (List.mem_cons_of_mem _ member))

end IpLayerFrontFitting

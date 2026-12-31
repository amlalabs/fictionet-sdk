import IpLayer.Lemmas.Queue.Pop
import IpLayer.Effect.PathPayload6
import IpLayer.Lemmas.Queue.HeadPath
import IpLayer.Lemmas.Queue.Begun
import IpLayer.Top.WholeDrops
import IpLayer.Lemmas.SpecFields.HostStep

/-! # The loop that drops the packets owed that are too long for their paths (`Icmp::drop_unfitting`)

`drop_unfitting_loop_drops` reads the loop on a ring alone, with no invariant of the host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {paths : Slice Pmtu6} {link : U32} {now expiry : U64}

/-- `limit` is what `path_payload6` gives the path of the packet `f`. -/
def LimitOf6 (paths : Slice Pmtu6) (link : U32) (now expiry : U64) (f : StackBoundary.Frame) (limit : U32) : Prop :=
  ∃ destination, destination6 f.bytes = natBytes 16 destination.val ∧
    path_payload6 paths link destination now expiry = ok limit

/-- The packet `f` is an IPv6 packet too long for its path. -/
def TooLong6 (paths : Slice Pmtu6) (link : U32) (now expiry : U64) (f : StackBoundary.Frame) : Prop :=
  40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6 ∧
    ∃ limit, LimitOf6 paths link now expiry f limit ∧ limit.val + 40 < f.bytes.length

/-- What the loop answers on the ring `ring` that owes `owed`: it drops the packets `gone`, each too long for its path,
with the rest of their datagrams, and says whether it dropped one. The first of those left, if it is an IPv6 packet, fits. -/
structure FrontFitted (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths : Slice Pmtu6) (link : U32)
    (now expiry : U64) (dropped : Bool) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (owed : List StackBoundary.Frame) (next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (gone left : List StackBoundary.Frame) : Prop where
  run : icmp.Icmp.drop_unfitting_loop mem ring paths link now expiry dropped =
    ok (dropped || !gone.isEmpty, next.queue, next.bytes, next.count, next.most, next.size, next.start, next.len)
  owes : Owes mem next left
  drops : WholeDrops (TooLong6 paths link now expiry) owed gone left
  fits : ∀ f rest, left = f :: rest → 40 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 6 →
    ∃ limit, LimitOf6 paths link now expiry f limit ∧ f.bytes.length ≤ limit.val + 40
  count : next.count = ring.count
  most : next.most = ring.most
  size : next.size = ring.size
  same : gone = [] → next = ring

private theorem drop_unfitting_loop_held (small : link.val ≤ 65535) :
    ∀ (held : List OwedMessage) {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (dropped : Bool),
      Holds mem ring held →
      ∃ next gone left, FrontFitted mem paths link now expiry dropped ring (held.flatMap OwedMessage.frames) next gone left
  | [], ring, dropped, holds => by
    have none_ : ¬ ring.len > 0#usize := by have := holds.held_len; rw [List.length_nil] at this; scalar_tac
    exact ⟨ring, [], [], {
      run := by rw [icmp.Icmp.drop_unfitting_loop]; simp [none_]
      owes := ⟨[], holds, rfl⟩
      drops := .nil, fits := nofun, count := rfl, most := rfl, size := rfl, same := fun _ => rfl }⟩
  | m :: held, ring, dropped, holds => by
    obtain ⟨ms, bs, r, slices, place⟩ := holds.head
    obtain ⟨bytes, header, head⟩ := place.path holds slices
    have some_ : ring.len > 0#usize := by have := place.some_; scalar_tac
    have sound := holds.sound m List.mem_cons_self
    have frames : (m :: held).flatMap OwedMessage.frames =
        m.first :: (m.after.flatMap OwedMessage.frames ++ held.flatMap OwedMessage.frames) := by
      rw [List.flatMap_cons, m.frames_cons, List.cons_append]
    have keeps : icmp.Icmp.drop_unfitting_loop mem ring paths link now expiry dropped =
          ok (dropped, ring.queue, ring.bytes, ring.count, ring.most, ring.size, ring.start, ring.len) →
        (40 ≤ m.first.bytes.length → byteAt m.first.bytes 0 / 16 = 6 →
          ∃ limit, LimitOf6 paths link now expiry m.first limit ∧ m.first.bytes.length ≤ limit.val + 40) →
        ∃ next gone left, FrontFitted mem paths link now expiry dropped ring ((m :: held).flatMap OwedMessage.frames)
          next gone left :=
      fun run fits => ⟨ring, [], _, {
        run := by simpa using run
        owes := ⟨_, holds, rfl⟩
        drops := .nil, fits := by rw [frames]; rintro _ _ ⟨⟩; exact fits, count := rfl, most := rfl, size := rfl
        same := fun _ => rfl }⟩
    cases header with
    | none =>
      exact keeps (by rw [icmp.Icmp.drop_unfitting_loop]; simp only [some_, ↓reduceIte, head.first, bind_ok, head.fixed])
        fun whole version => (head.none_ rfl sound ⟨whole, version⟩).elim
    | some header =>
      obtain ⟨limit, limited, value⟩ := IpLayerPmtu.path_payload6_spec paths link header.destination now expiry
      have below : limit.val ≤ link.val := by rw [value]; split_ifs <;> omega
      have cast : (UScalar.cast .Usize limit : Usize).val = limit.val := U32.cast_Usize_val_eq limit
      obtain ⟨most, sum, total⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize limit) (y := 40#usize)
        (by rw [cast]; scalar_tac))
      have total : most.val = limit.val + 40 := by rw [total, cast]; rfl
      obtain ⟨whole, version, to_⟩ := head.some_ header rfl sound
      have path : LimitOf6 paths link now expiry m.first limit := ⟨header.destination, to_, limited⟩
      obtain ⟨n, next, length⟩ := next_len_spec (place.message ▸ sound) (place.message ▸ place.long)
      rw [← place.message] at length
      have body : icmp.Icmp.drop_unfitting_loop mem ring paths link now expiry dropped =
          if n <= most then
            ok (dropped, ring.queue, ring.bytes, ring.count, ring.most, ring.size, ring.start, ring.len)
          else (do
            let next ← icmp.Icmp.drop_message mem ring
            icmp.Icmp.drop_unfitting_loop mem next paths link now expiry true) := by
        rw [icmp.Icmp.drop_unfitting_loop]
        simp only [some_, ↓reduceIte, head.first, bind_ok, head.fixed, slices.queue_ref, place.read, next, limited, lift, sum]
      by_cases long : n <= most
      · have fits : n.val ≤ most.val := long
        exact keeps (by rw [body, ite_eq_left long]) fun _ _ => ⟨limit, path, by omega⟩
      · have over : ¬ n.val ≤ most.val := long
        obtain ⟨shorter, drop, left, count, most', size⟩ := holds.drop_message slices
        obtain ⟨next, gone, left, fitted⟩ := drop_unfitting_loop_held small held true left
        exact ⟨next, m.first :: gone, left, {
          run := by rw [body, ite_eq_right long, drop, bind_ok, fitted.run]; simp
          owes := fitted.owes
          drops := by
            rw [frames]
            exact .cons ⟨whole, version, limit, path, by omega⟩
                (by rw [OwedMessage.drop_rest holds.sound holds.begun]; exact fitted.drops)
          fits := fitted.fits, count := fitted.count.trans count, most := fitted.most.trans most', size := fitted.size.trans size, same := nofun }⟩

theorem drop_unfitting_loop_drops (small : link.val ≤ 65535) {owed : List StackBoundary.Frame}
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (dropped : Bool) (owes : Owes mem ring owed) :
    ∃ next gone left, FrontFitted mem paths link now expiry dropped ring owed next gone left := by
  obtain ⟨held, holds, rfl⟩ := owes
  exact drop_unfitting_loop_held small held dropped holds

end IpLayerFrontFitting

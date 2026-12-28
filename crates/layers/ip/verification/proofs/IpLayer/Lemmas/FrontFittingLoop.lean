import IpLayer.Lemmas.Queue.Pop
import IpLayer.Effect.PathPayload6
import IpLayer.Lemmas.Queue.HeadPath
import IpLayer.Lemmas.Queue.Last
import IpLayer.Lemmas.SpecFields.HostStep

/-! # The loop that drops the packets owed that are too long for their paths (`Icmp::drop_unfitting`)

`drop_unfitting_loop_drops` reads the loop on a ring alone, with no invariant of the host. `drops_run`: the drops are
events, one for each message. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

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

/-- What the loop answers on the ring `ring` that owes `owed`: it drops the packets `gone`, each an IPv6 packet too
long for its path, and says whether it dropped one. The first of those left, if it is one, fits. -/
structure FrontFitted (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths : Slice Pmtu6) (link : U32)
    (now expiry : U64) (dropped : Bool) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (owed : List StackBoundary.Frame) (next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (gone left : List StackBoundary.Frame) : Prop where
  run : icmp.Icmp.drop_unfitting_loop mem ring paths link now expiry dropped =
    ok (dropped || !gone.isEmpty, next.queue, next.bytes, next.count, next.size, next.start, next.len)
  owes : Owes mem next left
  parts : owed = gone ++ left
  long : ∀ f ∈ gone, 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6 ∧
    ∃ limit, LimitOf6 paths link now expiry f limit ∧ limit.val + 40 < f.bytes.length
  fits : ∀ f rest, left = f :: rest → 40 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 6 →
    ∃ limit, LimitOf6 paths link now expiry f limit ∧ f.bytes.length ≤ limit.val + 40
  count : next.count = ring.count
  size : next.size = ring.size
  same : gone = [] → next = ring

private theorem drop_unfitting_loop_held (laws : MemLaws mem) (small : link.val ≤ 65535) :
    ∀ (held : List OwedMessage) {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (dropped : Bool),
      Holds mem ring held →
      ∃ next gone left, FrontFitted mem paths link now expiry dropped ring (held.flatMap OwedMessage.frames) next gone left
  | [], ring, dropped, holds => by
    have none_ : ¬ ring.len > 0#usize := by have := holds.held_len; rw [List.length_nil] at this; scalar_tac
    exact ⟨ring, [], [], {
      run := by rw [icmp.Icmp.drop_unfitting_loop]; simp [none_]
      owes := ⟨[], holds, rfl⟩
      parts := rfl, long := by simp, fits := nofun, count := rfl, size := rfl, same := fun _ => rfl }⟩
  | m :: held, ring, dropped, holds => by
    obtain ⟨ms, bs, r, slices, place⟩ := holds.head
    obtain ⟨bytes, header, head⟩ := place.path holds slices
    have some_ : ring.len > 0#usize := by have := place.some_; scalar_tac
    have sound := holds.sound m List.mem_cons_self
    have frames : (m :: held).flatMap OwedMessage.frames =
        m.first :: (m.after.flatMap OwedMessage.frames ++ held.flatMap OwedMessage.frames) := by
      rw [List.flatMap_cons, m.frames_cons, List.cons_append]
    have keeps : icmp.Icmp.drop_unfitting_loop mem ring paths link now expiry dropped =
          ok (dropped, ring.queue, ring.bytes, ring.count, ring.size, ring.start, ring.len) →
        (40 ≤ m.first.bytes.length → byteAt m.first.bytes 0 / 16 = 6 →
          ∃ limit, LimitOf6 paths link now expiry m.first limit ∧ m.first.bytes.length ≤ limit.val + 40) →
        ∃ next gone left, FrontFitted mem paths link now expiry dropped ring ((m :: held).flatMap OwedMessage.frames)
          next gone left :=
      fun run fits => ⟨ring, [], _, {
        run := by simpa using run
        owes := ⟨_, holds, rfl⟩
        parts := rfl, long := by simp, fits := by rw [frames]; rintro _ _ ⟨⟩; exact fits, count := rfl, size := rfl
        same := fun _ => rfl }⟩
    cases header with
    | none =>
      exact keeps (by rw [icmp.Icmp.drop_unfitting_loop]; simp only [some_, ↓reduceIte, head.first, bind_ok, head.fixed])
        fun whole version => (head.none_ rfl m sound rfl ⟨whole, version⟩).elim
    | some header =>
      obtain ⟨limit, limited, value⟩ := IpLayerPmtu.path_payload6_spec paths link header.destination now expiry
      have below : limit.val ≤ link.val := by rw [value]; split_ifs <;> omega
      have cast : (UScalar.cast .Usize limit : Usize).val = limit.val := U32.cast_Usize_val_eq limit
      obtain ⟨most, sum, total⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize limit) (y := 40#usize)
        (by rw [cast]; scalar_tac))
      have total : most.val = limit.val + 40 := by rw [total, cast]; rfl
      have named {f : StackBoundary.Frame}
          (six : ∃ now : OwedMessage, now.Sound ∧ now.toFrame = m.toFrame ∧ f = now.first) :
          40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6 ∧ LimitOf6 paths link now expiry f limit := by
        obtain ⟨now, sound, same, rfl⟩ := six
        obtain ⟨whole, version, to_⟩ := head.some_ header rfl now sound same
        exact ⟨whole, version, header.destination, to_, limited⟩
      have long_place := place.long
      rw [place.message] at sound long_place
      obtain ⟨n, next, length⟩ := next_len_spec sound long_place
      obtain ⟨r', last, len, message⟩ := last_spec sound long_place
      obtain ⟨before, parts, tail, end_, each⟩ := sound.frames_last
      rw [← message] at end_
      obtain ⟨n', next', length'⟩ := next_len_spec end_ (by rw [message, len]; exact long_place)
      rw [← place.message] at sound length message parts tail each
      have body : icmp.Icmp.drop_unfitting_loop mem ring paths link now expiry dropped =
          if n <= most then
            ok (dropped, ring.queue, ring.bytes, ring.count, ring.size, ring.start, ring.len)
          else if n' <= most then (do
            let (s, back) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut ring.queue
            let s ← Slice.update s ring.start r'
            ok (true, back s, ring.bytes, ring.count, ring.size, ring.start, ring.len))
          else (do
            let next ← icmp.Icmp.drop_message mem ring
            icmp.Icmp.drop_unfitting_loop mem next paths link now expiry true) := by
        rw [icmp.Icmp.drop_unfitting_loop]
        simp only [some_, ↓reduceIte, head.first, bind_ok, head.fixed, slices.queue_ref, place.read, next, limited,
            lift, sum,
          last, next']
      have last_named := named ⟨m.last, message ▸ end_, rfl, rfl⟩
      by_cases long : n <= most
      · have fits : n.val ≤ most.val := long
        exact keeps (by rw [body, ite_eq_left long]) fun _ _ => ⟨limit, (named ⟨m, sound, rfl, rfl⟩).2.2, by omega⟩
      have early : ∀ f ∈ before, 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6 ∧
          ∃ limit, LimitOf6 paths link now expiry f limit ∧ limit.val + 40 < f.bytes.length := fun f there => by
        obtain ⟨whole, version, path⟩ := named (each f there).2
        have : ¬ n.val ≤ most.val := long
        have := (each f there).1
        exact ⟨whole, version, limit, path, by omega⟩
      rw [message] at length'
      by_cases rest : n' <= most
      · have fits : n'.val ≤ most.val := rest
        have some_ : before ≠ [] := by
          rintro rfl
          rw [m.frames_cons, List.nil_append, tail, List.cons.injEq] at parts
          have : ¬ n.val ≤ most.val := long
          rw [← parts.1] at length'
          omega
        obtain ⟨queue, write, holds'⟩ := holds.set laws slices (i := 0) (by simp) (place := ring.start)
          (by rw [Nat.add_zero, Nat.mod_eq_of_lt holds.start_lt]) (r' := r') (len ▸ place.size) end_
        rw [message, List.set_cons_zero] at holds'
        refine ⟨{ ring with queue := queue }, before, _, {
          run := ?_, owes := ⟨_, holds', rfl⟩
          parts := by rw [List.flatMap_cons, List.flatMap_cons, parts, List.append_assoc]
          long := early
          fits := by rw [List.flatMap_cons, tail]; rintro _ _ ⟨⟩ _ _; exact ⟨limit, last_named.2.2, by omega⟩
          count := rfl, size := rfl, same := fun none_ => absurd none_ some_ }⟩
        obtain ⟨_, lend, write⟩ := Library.bind_ok_inv write
        obtain ⟨_, update, write⟩ := Library.bind_ok_inv write
        obtain rfl := Library.ok_inj write
        simp [body, long, rest, lend, uncurry, update, some_]
      · obtain ⟨shorter, drop, left, count, size⟩ := holds.drop_message slices
        obtain ⟨next, gone, left, fitted⟩ := drop_unfitting_loop_held laws small held true left
        exact ⟨next, m.frames ++ gone, left, {
          run := by rw [body, ite_eq_right long, ite_eq_right rest, drop, bind_ok, fitted.run]; simp [m.frames_cons]
          owes := fitted.owes, parts := by rw [List.flatMap_cons, fitted.parts, List.append_assoc]
          long := by
            have : ¬ n'.val ≤ most.val := rest
            rw [parts, tail]
            simp only [List.forall_mem_append, List.forall_mem_singleton]
            exact ⟨⟨early, last_named.1, last_named.2.1, limit, last_named.2.2, by omega⟩, fitted.long⟩
          fits := fitted.fits, count := fitted.count.trans count, size := fitted.size.trans size
          same := fun none_ => by simp [m.frames_cons] at none_ }⟩

theorem drop_unfitting_loop_drops (laws : MemLaws mem) (small : link.val ≤ 65535) {owed : List StackBoundary.Frame}
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (dropped : Bool) (owes : Owes mem ring owed) :
    ∃ next gone left, FrontFitted mem paths link now expiry dropped ring owed next gone left := by
  obtain ⟨held, holds, rfl⟩ := owes
  exact drop_unfitting_loop_held laws small held dropped holds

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

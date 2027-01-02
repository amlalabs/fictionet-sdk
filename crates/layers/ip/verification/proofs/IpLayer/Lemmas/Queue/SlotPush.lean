import IpLayer.Lemmas.Queue.ToFront
import IpLayer.Lemmas.Host.NoRoutes
import IpLayer.Lemmas.Host.SendsFrom6
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.WireMut
import IpLayer.Inv.Owes
import IpLayer.Inv.Limit
import IpLayer.Effect.Constants

/-! # The ICMP output ring (`icmp::Icmp`) and error rate limit (`icmp::Limit`)

This file: `slot_push`, `limit_take_ok`, and more. What leaves the ring is in `Front.lean` and `Pop.lean`. `Owes` is in `Inv/Owes.lean`, `LimitInv` in `Inv/Limit.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-! ## The ICMP output ring -/

/-- `Icmp.next` returns `q.count` when full, else `(q.start + q.len) % q.count`. -/
theorem next_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (_hc : 0 < q.count.val) (hs : q.start.val < q.count.val) (hl : q.len.val ≤ q.count.val)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ r, icmp.Icmp.next mem q = ok r ∧
      (q.len.val = q.count.val → r = q.count) ∧
      (q.len.val < q.count.val → r.val = (q.start.val + q.len.val) % q.count.val ∧ r.val < q.count.val) := by
  have hstep : icmp.Icmp.next mem q ⦃ r =>
      (q.len.val = q.count.val → r = q.count) ∧
      (q.len.val < q.count.val → r.val = (q.start.val + q.len.val) % q.count.val ∧ r.val < q.count.val) ⦄ := by
    unfold icmp.Icmp.next
    by_cases hfull : q.len >= q.count
    · have heq : q.len.val = q.count.val := by scalar_tac
      simp only [hfull, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ => trivial, fun hlt => by omega⟩
    · have hlt : q.len.val < q.count.val := by scalar_tac
      simp only [hfull, ↓reduceIte]
      step as ⟨a, ha⟩
      by_cases hwrap : a >= q.count
      · simp only [hwrap, ↓reduceIte]
        step as ⟨b, hb⟩
        refine ⟨fun h => by omega, fun _ => ?_⟩
        have hge : q.count.val ≤ q.start.val + q.len.val := by scalar_tac
        have hlt2 : q.start.val + q.len.val < q.count.val + q.count.val := by omega
        have hmod : (q.start.val + q.len.val) % q.count.val = q.start.val + q.len.val - q.count.val := by
          have := Nat.mod_eq_sub_mod hge
          rw [this, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by omega, by omega⟩
      · simp only [hwrap, ↓reduceIte, WP.spec_ok]
        have hlt1 : q.start.val + q.len.val < q.count.val := by scalar_tac
        exact ⟨fun h => by omega, fun _ => ⟨by rw [ha, Nat.mod_eq_of_lt hlt1], by omega⟩⟩
  exact ok_of_spec hstep

/-- The message just written: the first `n` octets of `s`, to `hop`, in fragments of `piece` octets, or whole when that is
zero. -/
def written (s : Slice U8) (n : Usize) (hop : fictionet_core.addresses.Address) (piece : Usize) (identification : U32) :
    OwedMessage :=
  { nextHop := addrOf hop, bytes := wire (s.val.take n.val), tos := 0, piece := piece.val, gone := 0,
    identification := identification.val }

section
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {held : List OwedMessage}

/-- What `Icmp::slot` does first: with too few octets free behind the last message, all move to the front. Then there are
enough exactly when the octets of all messages and the new ones are no more than the queue has. -/
theorem free_behind (laws : MemLaws mem) (holds : Holds mem q held) (len : Usize) :
    ∃ bs free queue bytes tail bs' free', mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs ∧
      Slice.len bs - q.tail = ok free ∧ (if len > free then icmp.Icmp.move_to_front mem q else ok q) = ok { q with queue, bytes, tail } ∧
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok bs' ∧ Slice.len bs' - tail = ok free' ∧
      Holds mem { q with queue, bytes, tail } held ∧ Written mem q.bytes bytes ∧
      free'.val = bs'.length - tail.val ∧ (len.val ≤ free'.val ↔ octets held + len.val ≤ size mem q.bytes) := by
  obtain ⟨_, bs, _, slices⟩ := holds.slices
  have inside := slices.tail_le
  have tail := slices.tail
  have length := size_eq slices.bytes_ref
  obtain ⟨free, sub, freev⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len bs) (y := q.tail) (by scalar_tac))
  have freev := freev.1
  by_cases more : len > free
  · obtain ⟨queue, bytes, tail', run, holds', last, written⟩ := move_to_front_spec laws holds
    obtain ⟨_, bs', _, slices'⟩ := holds'.slices
    have inside' := slices'.tail_le
    have length' := written.length slices.bytes_ref slices'.bytes_ref
    obtain ⟨free', sub', freev'⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len bs') (y := tail') (by scalar_tac))
    have freev' := freev'.1
    exact ⟨bs, free, queue, bytes, tail', bs', free', slices.bytes_ref, sub, by simpa only [more, ↓reduceIte] using run,
      slices'.bytes_ref, sub', holds', written, by scalar_tac, by rw [length]; scalar_tac⟩
  · exact ⟨bs, free, q.queue, q.bytes, q.tail, bs, free, slices.bytes_ref, sub, by simp only [more, ↓reduceIte],
      slices.bytes_ref, sub, holds, .rfl, by scalar_tac, by rw [length]; scalar_tac⟩

/-- `Icmp::push_fragmented` after `n` octets were written behind the last message: the queue holds one message more. -/
theorem push_fragmented_spec (laws : MemLaws mem) (holds : Holds mem q held) {bs : Slice U8}
    (bytes : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs) (place : q.len.val < q.count.val)
    {n : Usize} (fits : q.tail.val + n.val ≤ bs.length) {hop : fictionet_core.addresses.Address} {piece : Usize}
    {identification : U32} {m : OwedMessage}
    (new : m = messageAt { offset := q.tail, len := n, hop, piece, gone := 0#usize, identification } bs) (sound : m.Sound)
    (takes : Takes mem q held n.val) :
    ∃ queue len tail, icmp.Icmp.push_fragmented mem q n hop piece identification = ok { q with queue, len, tail } ∧
      Holds mem { q with queue, len, tail } (held ++ [m]) := by
  obtain ⟨ms, bs', front, slices⟩ := holds.slices
  obtain rfl : bs' = bs := Library.ok_inj (slices.bytes_ref.symm.trans bytes)
  have start := holds.start_lt
  have length := holds.held_len
  have places := slices.message_room
  have tail := slices.tail
  have length_ := bs'.property
  obtain ⟨at_, next, _, next'⟩ := next_spec mem q (by omega) start holds.len_le holds.count_twice
  obtain ⟨atv, inside⟩ := next' place
  have free : at_ ≠ q.count := fun eq => by rw [eq] at inside; omega
  obtain ⟨write, lent, reads⟩ := laws.mutM q.queue ms slices.queue_ref
  obtain ⟨ms', set, msv⟩ := ok_of_spec (Slice.update_spec ms at_
    { offset := q.tail, len := n, hop, piece, gone := 0#usize, identification } (by omega))
  have msv' : ms'.val = ms.val.set at_.val { offset := q.tail, len := n, hop, piece, gone := 0#usize, identification } := by
    rw [msv]; simp [Slice.set, Slice.setAtNat]
  have msLength : ms'.length = ms.length := by simp only [Slice.length, msv', List.length_set]
  obtain ⟨len', addLen, lenv⟩ := ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  obtain ⟨tail', addTail, tailv⟩ := ok_of_spec (Usize.add_spec (x := q.tail) (y := n) (by scalar_tac))
  have lenv' : len'.val = q.len.val + 1 := lenv
  have short := new ▸ messageAt_length (r := { offset := q.tail, len := n, hop, piece, gone := 0#usize, identification })
    (bs := bs') (by simp only []; omega)
  refine ⟨write ms', len', tail', ?_, {
    start_lt := start, len_le := by simp only []; omega, count_twice := holds.count_twice
    held_len := by simp only [List.length_append, List.length_singleton]; omega
    sound := by simpa [or_imp, forall_and] using ⟨holds.sound, sound⟩
    begun := ?_
    longest_le := holds.longest_le
    packed := by simpa [Takes, short] using takes
    slices := ⟨ms', bs', front, {
      queue_ref := reads ms' msLength, bytes_ref := bytes, message_room := msLength ▸ places
      row := (row_append _ _).2 ⟨slices.row.kept (fun i inside => ?_) (fun _ _ _ => rfl) le_rfl, ?_⟩
      tail := by simp only [octets_append, octets_cons, octets_nil, short]; omega
      empty := by simp }⟩ }⟩
  · simp only [icmp.Icmp.push_fragmented, next, bind_ok, free, ↓reduceIte, lent, uncurry_apply_pair, set, addLen, addTail]
  · have begun := holds.begun
    cases held with
    | nil => simp
    | cons => subst new; simpa [or_imp, forall_and, messageAt] using begun
  · rw [msv', List.getElem?_set_ne]
    rw [atv]
    exact fun eq => absurd (IpLayerReroute.ring_index_inj _ _ _ _ place (by omega) eq) (by omega)
  · refine ⟨_, ?_, tail, by simp only []; omega, new, trivial⟩
    rw [Nat.zero_add, length, ← atv, msv', List.getElem?_set_self (by simp only [Slice.length] at places; omega)]

/-- With room for `len` octets, `Icmp::slot` gives them. Once `s` is written there, `Icmp::push_fragmented` adds its message
behind those the ring owes. -/
theorem slot_push (laws : MemLaws mem) {fs : List StackBoundary.Frame} {len : Usize} (room : HasRoom mem q fs len.val) :
    ∃ slot back, icmp.Icmp.slot mem q len = ok (some slot, back) ∧ slot.length = len.val ∧
      ∀ s : Slice U8, s.length = len.val → ∀ (hop : fictionet_core.addresses.Address) (piece : Usize) (identification : U32),
        (written s len hop piece identification).Sound →
        ∃ q', icmp.Icmp.push_fragmented mem (back (some s)) len hop piece identification = ok q' ∧
          Owes mem q' (fs ++ (written s len hop piece identification).frames) ∧ SameQueue mem [] q q' := by
  obtain ⟨held, holds, rfl, place, fits, takes⟩ := room
  obtain ⟨bs₀, free, queue, bytes, tail, bs, free', read₀, sub, run, read, sub', holds', kept, freev, enough⟩ :=
    free_behind laws holds len
  have enough := enough.2 fits
  have few : ¬ len > free' := Nat.not_lt.2 enough
  have open_ : ¬ q.len >= q.count := by scalar_tac
  obtain ⟨ms, bs₁, front, slices⟩ := holds'.slices
  obtain rfl : bs₁ = bs := Library.ok_inj (slices.bytes_ref.symm.trans read)
  have inside := slices.tail_le
  have last := slices.tail
  simp only [] at inside last
  obtain ⟨write, lent, reads⟩ := laws.write read
  obtain ⟨stop, add, stopv⟩ := ok_of_spec (Usize.add_spec (x := tail) (y := len) (by have := bs₁.property; scalar_tac))
  have stopv : stop.val = tail.val + len.val := stopv
  obtain ⟨slot, back, index, window⟩ := slice_range_mut_ok bs₁ { start := tail, «end» := stop } (by simp only []; omega)
    (by simp only []; omega)
  refine ⟨slot, fun o => { q with queue, bytes := write (back (o.getD slot)), tail }, ?_, by rw [window.length_eq]; simp only []; omega,
    fun s length hop piece identification sound => ?_⟩
  · simp only [icmp.Icmp.slot, open_, ↓reduceIte, read₀, sub, run, bind_ok, read, sub', few, lent, uncurry_apply_pair, add, index]
    exact congrArg (fun f => ok (some slot, f)) (funext fun o => by cases o <;> rfl)
  have backv := window.back_eq s
  have same : (back s).length = bs₁.length := by simp only [Slice.length, backv, List.length_setSlice!]
  obtain ⟨read', kept'⟩ := reads _ same
  have stays : Holds mem { q with queue, bytes := write (back s), tail } held := { holds' with
    packed := kept'.size ▸ holds'.packed
    slices := ⟨ms, back s, front, { slices with
      bytes_ref := read'
      row := slices.row.kept (fun _ _ => rfl) (fun p _ before => by
        rw [backv, List.setSlice!_getElem?_prefix _ _ _ _ (by simp only []; omega)]) same.ge }⟩ }
  have kept := kept.trans kept'
  suffices new : _ by
    obtain ⟨queue', len', tail', run, holds'⟩ := push_fragmented_spec laws stays read' place (n := len) (hop := hop) (piece := piece)
      (identification := identification) (by simp only []; omega) new sound (by rw [Takes]; simp only [kept.size]; exact takes)
    exact ⟨_, run, ⟨_, holds', by simp⟩, ⟨rfl, rfl, rfl, rfl, kept.later⟩⟩
  simp only [written, messageAt, OwedMessage.mk.injEq, StackBoundary.Frame.mk.injEq, true_and, and_true]
  refine ⟨congrArg wire (List.ext_getElem? fun j => ?_), rfl⟩
  simp only [List.getElem?_take, List.getElem?_drop]
  simp only [Slice.length] at length inside freev
  split
  · rw [backv, List.setSlice!_getElem?_middle _ _ _ _ (by dsimp only; omega)]
    congr 1
    simp only []
    omega
  · rfl

end

/-! ## `icmp::Limit` vs `Icmp6RateLimited 10 10` (RFC 4443 2.4 (f)) -/

theorem limitInv_new :
    icmp.Limit.new = ok { tokens := 10#u64, last := 0#u64 } ∧
      LimitInv { tokens := 10#u64, last := 0#u64 } [] := by
  have hB : icmp.BURST = 10#u64 := IpEffect.icmp_BURST_eq
  refine ⟨by unfold icmp.Limit.new; rw [hB],
    by refine { tokens_le := by decide, past_le_last := by simp, rate_limited := fun _ _ => by simp,
                potential := fun _ => by simp, tight := fun h => absurd h (by decide) }⟩

theorem limitInv_rateLimited (lim : icmp.Limit) (past : List Nat)
    (h : LimitInv lim past) : Icmp6RateLimited 9 1 (past.map (· / 100)) := h.rate_limited

/-- A token limit answers at any time: it takes one token at most, and allows the error when one was left. -/
theorem limit_take_spends (lim : icmp.Limit) (now : U64) (htok : lim.tokens.val ≤ 10) :
    ∃ allowed lim', icmp.Limit.take lim now = ok (allowed, lim') ∧ lim'.tokens.val ≤ 10 ∧
      lim.tokens.val ≤ lim'.tokens.val + 1 ∧ (0 < lim.tokens.val → allowed = true) := by
  have hB : icmp.BURST = 10#u64 := IpEffect.icmp_BURST_eq
  have htake : icmp.Limit.take lim now ⦃ res => res.2.tokens.val ≤ 10 ∧
      lim.tokens.val ≤ res.2.tokens.val + 1 ∧ (0 < lim.tokens.val → res.1 = true) ⦄ := by
    unfold icmp.Limit.take
    step as ⟨nt, hnt⟩
    step as ⟨lt, hlt⟩
    by_cases hgt : nt > lt
    · simp only [hgt, ↓reduceIte, hB]
      have hgtv : lt.val < nt.val := by scalar_tac
      step as ⟨el, hel⟩
      step as ⟨rm, hrm⟩
      by_cases hge : el >= rm
      · simp only [hge, ↓reduceIte, bind_ok]
        have hne0 : ¬ (10#u64 = 0#u64) := by decide
        simp only [hne0, ↓reduceIte]
        step as ⟨r, hr⟩
        exact ⟨by omega, by omega, fun _ => trivial⟩
      · simp only [hge, ↓reduceIte]
        have hlt_el : el.val < rm.val := by scalar_tac
        step as ⟨sum, hsum⟩
        by_cases hz : sum = 0#u64
        · have : sum.val = 0 := by rw [hz]; rfl
          omega
        · simp only [hz, ↓reduceIte]
          have hpos : 0 < sum.val := by
            have : sum.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
            omega
          step as ⟨r, hr⟩
          exact ⟨by omega, by omega, fun _ => trivial⟩
    · simp only [hgt, ↓reduceIte]
      rw [bind_ok]
      change (if lim.tokens = 0#u64 then ok (false, ({ tokens := lim.tokens, last := lim.last } : icmp.Limit))
        else do
          let i2 ← lim.tokens - 1#u64
          ok (true, ({ tokens := i2, last := lim.last } : icmp.Limit))) ⦃ res => res.2.tokens.val ≤ 10 ∧
      lim.tokens.val ≤ res.2.tokens.val + 1 ∧ (0 < lim.tokens.val → res.1 = true) ⦄
      by_cases hz : lim.tokens = 0#u64
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), WP.spec_ok]
        exact ⟨htok, Nat.le_succ _, fun some_ => absurd (congrArg UScalar.val hz) (Nat.pos_iff_ne_zero.mp some_)⟩
      · simp only [hz, ↓reduceIte]
        have hpos : 0 < lim.tokens.val := by
          have : lim.tokens.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
          omega
        step as ⟨r, hr⟩
        exact ⟨by omega, by omega, fun _ => trivial⟩
  obtain ⟨⟨b, l'⟩, hok, hle⟩ := ok_of_spec htake
  exact ⟨b, l', hok, hle⟩

/-- `icmp.Limit.take` always succeeds (`ok (allowed, lim')`) for any token count
`≤ 10` (used for the separate IPv4 error rate limit `host.limit4`). -/
theorem limit_take_ok (lim : icmp.Limit) (now : U64) (htok : lim.tokens.val ≤ 10) :
    ∃ allowed lim', icmp.Limit.take lim now = ok (allowed, lim') ∧ lim'.tokens.val ≤ 10 :=
  have ⟨allowed, lim', run, tokens, _⟩ := limit_take_spends lim now htok
  ⟨allowed, lim', run, tokens⟩

end IpLayerQueue

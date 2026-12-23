import LinkLayer.Effect.Discovery.ExpireAnycastOwed

/-! # `discovery.Link.resolve_owed_na`: the frames owed to an address whose link address is known now

A frame owed to the address gets the link address. An anycast advertisement that
waited too long is taken off instead. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkMarkFree (Row rowOf bind_congr' ite_congr')

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
  (now : U64) (destination : U128) (link : Std.Array U8 6#usize) (size : Usize)

/-- `ResolveOwed mem now destination link size s k s'`: the pass on `s` from place `k` leaves `s'`. -/
inductive ResolveOwed : Link M A N O N6 R6 D6 Ow OU → Usize → Link M A N O N6 R6 D6 Ow OU → Prop
  /-- Every place was looked at. -/
  | past {s : Link M A N O N6 R6 D6 Ow OU} {k : Usize} (last : ¬ k < s.owed_len) : ResolveOwed s k s
  /-- The frame is not for the address: it stays as it is. -/
  | other {s s' : Link M A N O N6 R6 D6 Ow OU} {k next : Usize} {item : Owed} (at_ : OwedAt mem size s k item)
      (away : ∀ out, item = .Nd out → out.destination ≠ destination) (step : k + 1#usize = ok next)
      (rest : ResolveOwed s next s') : ResolveOwed s k s'
  /-- It waited too long: it is taken off. -/
  | drop {s popped s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize} {out : ndwire.NdOut} {taken : Owed}
      (at_ : OwedAt mem size s k (.Nd out)) (here : out.destination = destination)
      (over : anycastOver mem now s (.Nd out) = ok true) (pop : Link.pop_owed mem s k = ok (taken, popped))
      (rest : ResolveOwed popped k s') : ResolveOwed s k s'
  /-- It gets the link address. -/
  | write {s s' : Link M A N O N6 R6 D6 Ow OU} {k next place : Usize} {out : ndwire.NdOut} {ring written : Slice Owed}
      {put : Slice Owed → Ow} (at_ : OwedAt mem size s k (.Nd out)) (here : out.destination = destination)
      (stays : anycastOver mem now s (.Nd out) = ok false) (ringAt : ring_at s.owed_start k size = ok place)
      (read : mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (ring, put))
      (set : Slice.update ring place (.Nd { out with «to» := link }) = ok written) (step : k + 1#usize = ok next)
      (rest : ResolveOwed { s with owed := put written } next s') : ResolveOwed s k s'

/-- One round of the pass, with `loop` for the rounds after it. -/
private def resolveRound (loop : Link M A N O N6 R6 D6 Ow OU → Usize → Result (Row M A N O N6 R6 D6 Ow OU))
    (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) : Result (Row M A N O N6 R6 D6 Ow OU) :=
  if k < s.owed_len then do
    let place ← ring_at s.owed_start k size
    let ring ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed
    let item ← Slice.index_usize ring place
    match item with
    | .Arp _ => do
      let next ← k + 1#usize
      loop s next
    | .Nd out =>
      if out.destination = destination then do
        let over ← anycastOver mem now s (.Nd out)
        if over then do
          let (_, popped) ← Link.pop_owed mem s k
          loop popped k
        else do
          let (places, put) ← mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed
          let written ← Slice.update places place (.Nd { out with «to» := link })
          let next ← k + 1#usize
          loop { s with owed := put written } next
      else do
        let next ← k + 1#usize
        loop s next
  else ok (rowOf s)

private abbrev resolveLoop (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) : Result (Row M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.resolve_owed_na_loop mem s now destination link size k

private theorem resolve_round (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) :
    resolveLoop mem now destination link size s k =
      resolveRound mem now destination link size (resolveLoop mem now destination link size) s k := by
  unfold resolveLoop
  rw [discovery.Link.resolve_owed_na_loop.eq_1]
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr' fun place => bind_congr' fun _ => bind_congr' fun item => ?_
  cases item with
  | Arp _ => rfl
  | Nd out =>
    refine ite_congr' (fun _ => ?_) (fun _ => rfl)
    obtain ⟨_, _, _, _, _, at_⟩ := out
    cases at_ with
    | Never =>
      simp only [anycastOver, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | At t =>
      simp only [anycastOver, Std.bind_assoc]
      refine bind_congr' fun _ => bind_congr' fun over => ?_
      cases over <;> simp only [↓reduceIte, Bool.false_eq_true, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]

variable {mem now destination link size}

private theorem resolve_of_run : ∀ (n : Nat) (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize)
    (row : Row M A N O N6 R6 D6 Ow OU), s.owed_len.val + (Usize.max - k.val) ≤ n →
      resolveLoop mem now destination link size s k = ok row →
      ∃ s', row = rowOf s' ∧ ResolveOwed mem now destination link size s k s' := by
  intro n
  induction n with
  | zero =>
    intro s k row room run
    have last : ¬ k < s.owed_len := by scalar_tac
    rw [resolve_round, resolveRound, ite_eq_right last] at run
    exact ⟨s, (Library.ok_inj run).symm, .past last⟩
  | succ n ih =>
    intro s k row room run
    by_cases more : k < s.owed_len
    · have one : (1#usize).val = 1 := rfl
      have inRing : k.val < s.owed_len.val := more
      have bound : s.owed_len.val ≤ Usize.max := by scalar_tac
      rw [resolve_round, resolveRound, ite_eq_left more] at run
      obtain ⟨place, ringAt, run⟩ := Library.bind_ok_inv run
      obtain ⟨ring, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨item, found, run⟩ := Library.bind_ok_inv run
      have at_ : OwedAt mem size s k item := ⟨more, place, ring, ringAt, read, found⟩
      cases item with
      | Arp _ =>
        obtain ⟨next, step, run⟩ := Library.bind_ok_inv run
        have nextVal := Library.add_val step
        obtain ⟨s', same, rest⟩ := ih s next row (by omega) run
        exact ⟨s', same, .other at_ (fun _ h => nomatch h) step rest⟩
      | Nd out =>
        dsimp only at run
        by_cases here : out.destination = destination
        · rw [ite_eq_left here] at run
          obtain ⟨over, test, run⟩ := Library.bind_ok_inv run
          cases over with
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨⟨taken, popped⟩, pop, run⟩ := Library.bind_ok_inv run
            have fewer := pop_owed_len mem pop
            obtain ⟨s', same, rest⟩ := ih popped k row (by omega) run
            exact ⟨s', same, .drop at_ here test pop rest⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨⟨places, put⟩, reads, run⟩ := Library.bind_ok_inv run
            obtain ⟨written, set, run⟩ := Library.bind_ok_inv run
            obtain ⟨next, step, run⟩ := Library.bind_ok_inv run
            have nextVal := Library.add_val step
            obtain ⟨s', same, rest⟩ := ih { s with owed := put written } next row (by dsimp only; omega) run
            exact ⟨s', same, .write at_ here test ringAt reads set step rest⟩
        · rw [ite_eq_right here] at run
          obtain ⟨next, step, run⟩ := Library.bind_ok_inv run
          have nextVal := Library.add_val step
          obtain ⟨s', same, rest⟩ := ih s next row (by omega) run
          exact ⟨s', same, .other at_ (fun _ h => by cases h; exact here) step rest⟩
    · rw [resolve_round, resolveRound, ite_eq_right more] at run
      exact ⟨s, (Library.ok_inj run).symm, .past more⟩

private theorem run_of_resolve {s s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize}
    (pass : ResolveOwed mem now destination link size s k s') :
    resolveLoop mem now destination link size s k = ok (rowOf s') := by
  induction pass with
  | past last => rw [resolve_round, resolveRound, ite_eq_right last]
  | @other _ _ _ _ item at_ away step _ ih =>
    obtain ⟨more, place, ring, ringAt, read, found⟩ := at_
    rw [resolve_round, resolveRound, ite_eq_left more]
    simp only [ringAt, read, found, Std.bind_ok]
    cases item with
    | Arp _ => simp only [step, Std.bind_ok, ih]
    | Nd out => simp only [away out rfl, ↓reduceIte, step, Std.bind_ok, ih]
  | drop at_ here over pop _ ih =>
    obtain ⟨more, place, ring, ringAt, read, found⟩ := at_
    rw [resolve_round, resolveRound, ite_eq_left more]
    simp only [ringAt, read, found, here, over, pop, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, ih]
  | write at_ here stays ringAt read set step _ ih =>
    obtain ⟨more, place, ring, ringAt', read', found⟩ := at_
    obtain rfl := Library.ok_inj (ringAt.symm.trans ringAt')
    rw [resolve_round, resolveRound, ite_eq_left more]
    simp only [ringAt, read', found, Std.bind_ok]
    rw [ite_eq_left here]
    simp only [stays, read, set, step, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ih]

private theorem resolve_loop_effect (s s' : Link M A N O N6 R6 D6 Ow OU) (k : Usize) :
    resolveLoop mem now destination link size s k = ok (rowOf s') ↔
      ResolveOwed mem now destination link size s k s' := by
  refine ⟨fun run => ?_, run_of_resolve⟩
  obtain ⟨final, same, pass⟩ := resolve_of_run _ s k _ (le_refl _) run
  have : s' = final := by
    simp only [rowOf, Prod.mk.injEq] at same
    cases s'; cases final; simpa using same
  exact this ▸ pass

/-- The pass changes the ring of frames owed, its start and its length alone. -/
theorem resolve_keeps_parts {s s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize}
    (pass : ResolveOwed mem now destination link size s k s') :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  induction pass with
  | past _ => exact .refl _ _
  | other _ _ _ _ ih => exact ih
  | drop _ _ _ pop _ ih => exact ((pop_owed_keeps_parts mem pop).trans ih).mono (by decide)
  | @write s _ _ _ _ _ _ written put _ _ _ _ _ _ _ _ ih =>
    have first : LinkRecord.Keeps [.owed] s { s with owed := put written } := by frame_same
    exact (first.trans ih).mono (by decide)

theorem resolve_frame {s s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize}
    (pass : ResolveOwed mem now destination link size s k s') :
    s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } := by
  induction pass with
  | past _ => rfl
  | other _ _ _ _ ih => exact ih
  | drop _ _ _ pop _ ih => cases (pop_owed_effect mem _ _ _ _).mp pop <;> exact ih
  | write _ _ _ _ _ _ _ _ ih => exact ih

private theorem resolve_len {s s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize}
    (pass : ResolveOwed mem now destination link size s k s') : s'.owed_len.val ≤ s.owed_len.val := by
  induction pass with
  | past _ => exact le_refl _
  | other _ _ _ _ ih => exact ih
  | drop _ _ _ pop _ ih => have fewer := pop_owed_len mem pop; omega
  | write _ _ _ _ _ _ _ _ ih => exact ih

/-- The pass reads the ring of frames owed and the last two deferrals alone. -/
private theorem resolve_ring (t s : Link M A N O N6 R6 D6 Ow OU) (last : t.last_deferral = s.last_deferral)
    (prior : t.prior_deferral = s.prior_deferral) :
    ∀ (n : Nat) (r : Link M A N O N6 R6 D6 Ow OU) (k : Usize), r.owed_len.val + (Usize.max - k.val) ≤ n →
      resolveLoop mem now destination link size (withRing t r) k =
        resolveLoop mem now destination link size (withRing s r) k >>= fun row => ok (ringRow t row) := by
  intro n
  induction n with
  | zero =>
    intro r k room
    have last : ¬ k < r.owed_len := by scalar_tac
    rw [resolve_round, resolve_round (s := withRing s r), resolveRound, resolveRound, ite_eq_right last,
      ite_eq_right last, bind_tc_eq, Std.bind_ok]
    rfl
  | succ n ih =>
    intro r k room
    by_cases more : k < r.owed_len
    · obtain ⟨next, step, nextVal⟩ := Library.usize_add_ok k 1#usize (by scalar_tac)
      obtain ⟨len, less, lenVal⟩ := Library.sub_ok r.owed_len 1#usize (by scalar_tac)
      have one : (1#usize).val = 1 := rfl
      have inRing : k.val < r.owed_len.val := more
      have bound : r.owed_len.val ≤ Usize.max := by scalar_tac
      rw [resolve_round, resolve_round (s := withRing s r), resolveRound, resolveRound, ite_eq_left more,
        ite_eq_left more]
      simp only [bind_tc_eq, Std.bind_assoc]
      refine bind_congr' fun place => bind_congr' fun ring => bind_congr' fun item => ?_
      cases item with
      | Arp _ =>
        simp only [step, Std.bind_ok]
        exact ih r next (by omega)
      | Nd out =>
        by_cases here : out.destination = destination
        · have blind : anycastOver mem now (withRing t r) (.Nd out) = anycastOver mem now (withRing s r) (.Nd out) := by
            simp only [anycastOver, deferred_before_eq, deferredBefore, last, prior]
          simp only [ite_eq_left here, blind, Std.bind_assoc]
          refine bind_congr' fun over => ?_
          cases over with
          | true =>
            simp only [↓reduceIte]
            rw [pop_owed_split mem (withRing t r) k len less, pop_owed_split mem (withRing s r) k len less]
            simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
            exact bind_congr' fun p => ih { r with owed := p.2.1, owed_start := p.2.2, owed_len := len } k
              (by dsimp only; omega)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
            refine bind_congr' fun places => ?_
            obtain ⟨places, put⟩ := places
            simp only [Std.uncurry_apply_pair, Std.bind_assoc, step, Std.bind_ok]
            exact bind_congr' fun written => ih { r with owed := put written } next (by dsimp only; omega)
        · simp only [ite_eq_right here, step, Std.bind_ok]
          exact ih r next (by omega)
    · rw [resolve_round, resolve_round (s := withRing s r), resolveRound, resolveRound, ite_eq_right more,
        ite_eq_right more, bind_tc_eq, Std.bind_ok]
      rfl

/-- `resolve_owed_na` has nothing to do: the link address is not known, no frame is owed, or the address is every node. -/
def ResolveSkips (s : Link M A N O N6 R6 D6 Ow OU) (destination : U128) (en : nd.Entry) : Prop :=
  en.reach = .Incomplete ∨ s.owed_len = 0#usize ∨ destination = nd.ALL_NODES

variable (mem)

theorem resolve_owed_na_skip {s : Link M A N O N6 R6 D6 Ow OU} {destination : U128} {en : nd.Entry} (now : U64)
    (skips : ResolveSkips s destination en) : discovery.Link.resolve_owed_na mem s now destination en = ok s := by
  unfold discovery.Link.resolve_owed_na
  rcases skips with same | same | same <;> cases reach : en.reach <;> simp_all

theorem resolve_owed_na_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (destination : U128) (en : nd.Entry)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.resolve_owed_na mem s now destination en = ok s' ↔
      ResolveSkips s destination en ∧ s' = s ∨
      ¬ ResolveSkips s destination en ∧
        ∃ ring, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring ∧
          ResolveOwed mem now destination en.link ring.len s 0#usize s' := by
  by_cases skips : ResolveSkips s destination en
  · rw [resolve_owed_na_skip mem now skips]
    simp only [skips, ok.injEq, true_and, not_true_eq_false, false_and, or_false, eq_comm]
  · obtain ⟨known, rest⟩ := not_or.mp skips
    obtain ⟨some, one⟩ := not_or.mp rest
    simp only [skips, not_false_eq_true, true_and, false_and, false_or]
    unfold discovery.Link.resolve_owed_na
    cases reach : en.reach
    case Incomplete => exact absurd reach known
    all_goals
      simp only [Std.bind_ok, some, one, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro run
        obtain ⟨ring, read, run⟩ := Library.bind_ok_inv run
        obtain ⟨row, loop, run⟩ := Library.bind_ok_inv run
        obtain rfl := Library.ok_inj run
        exact ⟨ring, read, (resolve_loop_effect _ _ _).mp loop⟩
      · rintro ⟨ring, read, pass⟩
        have loop := (resolve_loop_effect _ _ _).mpr pass
        simp only [resolveLoop] at loop
        simp only [read, Std.bind_ok, loop]
        rfl

theorem resolve_owed_na_keeps_parts {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {destination : U128}
    {en : nd.Entry} (run : discovery.Link.resolve_owed_na mem s now destination en = ok s') :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  rcases (resolve_owed_na_effect mem s now destination en s').mp run with ⟨_, rfl⟩ | ⟨_, _, _, pass⟩
  · exact .refl _ _
  · exact resolve_keeps_parts pass

theorem resolve_owed_na_frame {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {destination : U128}
    {en : nd.Entry} (run : discovery.Link.resolve_owed_na mem s now destination en = ok s') :
    s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } := by
  rcases (resolve_owed_na_effect mem s now destination en s').mp run with ⟨_, rfl⟩ | ⟨_, _, _, pass⟩
  · rfl
  · exact resolve_frame pass

/-- No more frames are owed than before. -/
theorem resolve_owed_na_len {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {destination : U128}
    {en : nd.Entry} (run : discovery.Link.resolve_owed_na mem s now destination en = ok s') :
    s'.owed_len.val ≤ s.owed_len.val := by
  rcases (resolve_owed_na_effect mem s now destination en s').mp run with ⟨_, rfl⟩ | ⟨_, _, _, pass⟩
  · exact le_refl _
  · exact resolve_len pass

/-- It reads the ring of frames owed and the last two deferrals alone: a link with the same ones is changed in the same way. -/
theorem resolve_owed_na_ring (s t : Link M A N O N6 R6 D6 Ow OU) (now : U64) (destination : U128) (en : nd.Entry)
    (owed : t.owed = s.owed) (start : t.owed_start = s.owed_start) (len : t.owed_len = s.owed_len)
    (last : t.last_deferral = s.last_deferral) (prior : t.prior_deferral = s.prior_deferral) :
    discovery.Link.resolve_owed_na mem t now destination en =
      discovery.Link.resolve_owed_na mem s now destination en >>= fun r => ok (withRing t r) := by
  have same : t = withRing t s := by cases t; simp only at owed start len; subst owed start len; rfl
  unfold discovery.Link.resolve_owed_na
  simp only [bind_tc_eq, Std.bind_assoc, owed, len]
  refine bind_congr' fun known => ?_
  cases (known || decide (s.owed_len = 0#usize)) || decide (destination = nd.ALL_NODES) with
  | true =>
    simp only [↓reduceIte, Std.bind_ok]
    exact congrArg ok same
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
    refine bind_congr' fun ring => ?_
    refine (congrArg (Std.bind · _) ((congrArg
      (discovery.Link.resolve_owed_na_loop mem · now destination en.link ring.len 0#usize) same).trans
      (resolve_ring t s last prior _ s 0#usize (le_refl _)))).trans ?_
    simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
    refine bind_congr' fun row => ?_
    simp only [LinkMarkFree.uncurry_eta, Std.bind_ok]
    rfl

end LinkEffect

namespace LinkMarkFree

/-- `discovery.Link.resolve_owed_na` with the deferral mark cleared on what it returns. -/
def resolveOwedNaN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (destination : U128) (en : nd.Entry) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.resolve_owed_na mem self now destination en >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.resolve_owed_na` is mark-free. -/
theorem resolveOwedNa_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (now : U64) (destination : U128) (en : nd.Entry) :
    discovery.Link.resolve_owed_na mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now destination en = (resolveOwedNaN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now destination en >>= fun r => ok (withMark d r)) := by
  have onMark := fun d => LinkEffect.resolve_owed_na_ring mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
    resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
    resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now destination en rfl rfl rfl rfl rfl
  unfold resolveOwedNaN
  rw [onMark d, onMark .Never]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  rfl

end LinkMarkFree

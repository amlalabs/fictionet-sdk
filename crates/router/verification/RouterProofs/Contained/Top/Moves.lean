import RouterAcceptance.Contained

/-! # Combinators and invariant induction for `RouterAccept.Contained`

Provides reusable building blocks over `RouterAccept.{Move, Moves, Step,
framesBy, handedOver, Allows, AllowsAll, Contained}` and algebraic accessor
lemmas for `View.{at, without, set, went, start}`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## `Moves` combinators -/

/-- A single `Move` lifted to `Moves`. -/
theorem moves_single {R : Type} (rule : Rule R) {v after : View R} {out : List Sent}
    (h : Move rule v out after) : Moves rule v out after := by
  simpa only [List.append_nil] using Moves.next h (Moves.none after)

/-- Sequential composition of two `Moves` derivations. -/
theorem moves_trans {R : Type} (rule : Rule R) {v mid after : View R} {out1 out2 : List Sent}
    (h1 : Moves rule v out1 mid) (h2 : Moves rule mid out2 after) :
    Moves rule v (out1 ++ out2) after := by
  induction h1 with
  | none _ => exact h2
  | next m _ ih =>
    rw [List.append_assoc]
    exact Moves.next m (ih h2)

/-- Lift a single-packet `Step` directly into `Moves`. -/
theorem moves_of_packet {R : Type} (rule : Rule R) {v after : View R}
    {before others new : List Kept} {k : Kept} {out : List Sent}
    (hheld : v.held = before ++ k :: others) (hstep : Step rule v k out new after) :
    Moves rule v out { after with held := before ++ new ++ others } :=
  moves_single rule (Move.packet hheld hstep)

/-- Drop a single held packet without emitting any output. -/
theorem moves_drop_packet {R : Type} (rule : Rule R) {v : View R}
    {before others : List Kept} {k : Kept}
    (hheld : v.held = before ++ k :: others) :
    Moves rule v [] { v with held := before ++ others } := by
  simpa only [List.append_nil] using moves_of_packet rule hheld Step.drops

private theorem moves_drop_sublist_aux {R : Type} (rule : Rule R) :
    ∀ {xs ys : List Kept}, xs.Sublist ys → ∀ (pre : List Kept) (v : View R),
      v.held = pre ++ ys → Moves rule v [] { v with held := pre ++ xs }
  | _, _, .slnil, pre, v, hheld => by
    have heq : { v with held := pre ++ [] } = v := by cases v; simp_all
    rw [heq]
    exact Moves.none v
  | xs, a :: ys, .cons _ hsub, pre, v, hheld => by
    have h1 : Moves rule v [] { v with held := pre ++ ys } := moves_drop_packet rule hheld
    have h2 : Moves rule { v with held := pre ++ ys } [] { v with held := pre ++ xs } :=
      moves_drop_sublist_aux rule hsub pre { v with held := pre ++ ys } rfl
    exact moves_trans rule h1 h2
  | a :: xs, _ :: ys, .cons_cons _ hsub, pre, v, hheld => by
    have h1 : v.held = (pre ++ [a]) ++ ys := by simpa only [List.append_assoc, List.singleton_append] using hheld
    have h2 := moves_drop_sublist_aux rule hsub (pre ++ [a]) v h1
    simpa only [List.append_assoc, List.singleton_append] using h2

/-- Drop any subset of `v.held`, retaining any sublist `kept`. -/
theorem moves_drop_sublist {R : Type} (rule : Rule R) (v : View R) {kept : List Kept}
    (hsub : kept.Sublist v.held) :
    Moves rule v [] { v with held := kept } :=
  moves_drop_sublist_aux rule hsub [] v rfl

/-- End a single unawaited lookup in `v.lookups`. -/
theorem moves_end_lookup {R : Type} (rule : Rule R) {v : View R}
    {before others : List Lookup} {l : Lookup}
    (hruns : v.lookups = before ++ l :: others) (halone : ∀ k ∈ v.held, ¬ k.Asked l.hop) :
    Moves rule v [] { v with lookups := before ++ others } :=
  moves_single rule (Move.ends hruns halone)

/-! ## `framesBy` and `handedOver` algebra -/

theorem framesBy_nil (p : Nat) : framesBy p [] = [] := rfl

theorem framesBy_append (p : Nat) (a b : List Sent) :
    framesBy p (a ++ b) = framesBy p a ++ framesBy p b :=
  List.filterMap_append

theorem framesBy_cons_frame (p q : Nat) (f : Octets) (rest : List Sent) :
    framesBy p (.frame q f :: rest) = if q = p then f :: framesBy p rest else framesBy p rest := by
  unfold framesBy
  simp only [List.filterMap_cons]
  by_cases h : q = p <;> simp [h]

theorem framesBy_cons_frame_same (p : Nat) (f : Octets) (rest : List Sent) :
    framesBy p (.frame p f :: rest) = f :: framesBy p rest := by
  rw [framesBy_cons_frame, ite_eq_left rfl]

theorem framesBy_cons_frame_ne {p q : Nat} (hne : q ≠ p) (f : Octets) (rest : List Sent) :
    framesBy p (.frame q f :: rest) = framesBy p rest := by
  rw [framesBy_cons_frame, ite_eq_right hne]

theorem framesBy_singleton_frame (p q : Nat) (f : Octets) :
    framesBy p [.frame q f] = if q = p then [f] else [] :=
  framesBy_cons_frame p q f []

theorem handedOver_append (a b : List Sent) :
    handedOver (a ++ b) = handedOver a ++ handedOver b :=
  List.filterMap_append

theorem handedOver_cons_frame (q : Nat) (f : Octets) (rest : List Sent) :
    handedOver (.frame q f :: rest) = handedOver rest := rfl

/-! ## `Allows`, `AllowsAll`, and invariant induction for `Contained` -/

/-- A refused call (`seen.taken = false`) that sent nothing is always allowed without changing `v`. -/
theorem allows_untaken {D R : Type} (rule : Rule R) (v : View R) (call : Call D R) (seen : Seen)
    (htaken : seen.taken = false) (hwent : ∀ p, seen.went p = []) (hhanded : seen.handed = none) :
    Allows rule v call seen v := by
  refine ⟨[], fun p => by rw [hwent p, framesBy_nil], by rw [hhanded]; rfl, ?_⟩
  simp only [htaken, Bool.false_eq_true, ↓reduceIte, and_self]

/-- General `Allows` constructor for an accepted call (`seen.taken = true`). -/
theorem allows_of_moves {D R : Type} (rule : Rule R) {v after : View R}
    {call : Call D R} {seen : Seen} {sent : List Sent}
    (htaken : seen.taken = true)
    (hwent : ∀ p, seen.went p = framesBy p sent)
    (hhanded : seen.handed.toList = handedOver sent)
    (hmoves : Moves rule (v.begin seen call) sent after)
    (htime : after.InTime seen call) :
    Allows rule v call seen after := by
  refine ⟨sent, hwent, hhanded, ?_⟩
  simp only [htaken, ↓reduceIte]
  exact ⟨hmoves, htime⟩

/-- Accepted call that emits no frames and hands no packet over, via zero-output moves. -/
theorem allows_of_moves_no_send {D R : Type} (rule : Rule R) {v after : View R}
    {call : Call D R} {seen : Seen}
    (htaken : seen.taken = true)
    (hwent : ∀ p, seen.went p = []) (hhanded : seen.handed = none)
    (hmoves : Moves rule (v.begin seen call) [] after)
    (htime : after.InTime seen call) :
    Allows rule v call seen after :=
  allows_of_moves rule htaken (fun p => by rw [hwent p, framesBy_nil])
    (by rw [hhanded]; rfl) hmoves htime

/-- Any non-`.poll` accepted call that emits no frames and hands no packet over is immediately
allowed at `v.begin seen call`. -/
theorem allows_trivial_no_send {D R : Type} (rule : Rule R) (v : View R)
    (call : Call D R) (seen : Seen)
    (htaken : seen.taken = true) (hwent : ∀ p, seen.went p = []) (hhanded : seen.handed = none)
    (hnotPoll : ∀ now, call ≠ .poll now) :
    Allows rule v call seen (v.begin seen call) := by
  refine allows_of_moves_no_send rule htaken hwent hhanded (Moves.none _) ?_
  cases call with
  | poll now => exact absurd rfl (hnotPoll now)
  | _ => trivial

/-! ## Permutation invariance on `View.held` (`MovesPerm`, `AllowsPerm`) -/

private theorem perm_split_of_mem {α : Type} {h1 before others : List α} {k : α}
    (hp : h1.Perm (before ++ k :: others)) :
    ∃ b1 o1, h1 = b1 ++ k :: o1 ∧ (b1 ++ o1).Perm (before ++ others) := by
  have hk : k ∈ h1 := hp.symm.subset (by simp)
  obtain ⟨b1, o1, rfl⟩ := List.mem_iff_append.mp hk
  refine ⟨b1, o1, rfl, ?_⟩
  have h1 : (k :: (b1 ++ o1)).Perm (k :: (before ++ others)) :=
    (List.perm_middle.symm.trans hp).trans List.perm_middle
  exact h1.cons_inv

private theorem perm_insert_middle {α : Type} {b1 o1 before others new : List α}
    (hp : (b1 ++ o1).Perm (before ++ others)) :
    (b1 ++ new ++ o1).Perm (before ++ new ++ others) := by
  have h1 : (b1 ++ new ++ o1).Perm (new ++ (b1 ++ o1)) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := b1) (l₂ := new)).append_right o1
  have h2 : (new ++ (before ++ others)).Perm (before ++ new ++ others) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := new) (l₂ := before)).append_right others
  exact (h1.trans (hp.append_left new)).trans h2

private theorem view_looks_of_held_perm {R : Type} {v : View R} {h1 : List Kept}
    {a : Nat × Octets} {ls : List Lookup}
    (hp : h1.Perm v.held) (hl : v.Looks a ls) :
    ({ v with held := h1 } : View R).Looks a ls := by
  cases hl with
  | joins runs same goesOn => exact .joins runs same goesOn
  | begins hnone hfirst => exact .begins hnone (fun k hk => hfirst k (hp.subset hk))

private theorem view_way_with_held {R : Type} {v : View R} {h1 : List Kept}
    {src : Origin} {made : Bool} {a : Octets} {hop : Hop}
    (h : v.Way src made a hop) : ({ v with held := h1 } : View R).Way src made a hop := by
  cases h with
  | mine own => exact .mine own
  | group came many => exact .group came many
  | back came link other may out => exact .back came link other may out
  | near far net longest over one out => exact .near far net longest over one out
  | route far best over one out => exact .route far best over one out
  | toItself far best over one own => exact .toItself far best over one own
  | broadcast many best alone out => exact .broadcast many best alone out
  | groupRoute many best groups out => exact .groupRoute many best groups out

private theorem view_way_with_held_iff {R : Type} {v : View R} {h1 : List Kept}
    {src : Origin} {made : Bool} {a : Octets} {hop : Hop} :
    ({ v with held := h1 } : View R).Way src made a hop ↔ v.Way src made a hop :=
  ⟨fun h => by have := view_way_with_held (h1 := v.held) h; cases v; exact this, view_way_with_held⟩

private theorem view_mayTell_with_held {R : Type} {v : View R} {h1 : List Kept} {k : Kept}
    (h : v.MayTell k) : ({ v with held := h1 } : View R).MayTell k :=
  ⟨h.first, h.before, h.now, h.rate⟩

private theorem view_lost_with_held {R : Type} {v : View R} {h1 : List Kept} {k : Kept}
    (h : v.Lost k) : ({ v with held := h1 } : View R).Lost k :=
  ⟨h.1, fun a hop hn hw => h.2 a hop hn (view_way_with_held_iff.mp hw)⟩

private theorem view_error4_with_held {R : Type} {v : View R} {h1 : List Kept}
    {k : Kept} {t c : Nat} {rest : Octets}
    (h : v.Error4 k t c rest) : ({ v with held := h1 } : View R).Error4 k t c rest := by
  cases h with
  | noRoute lost => exact .noRoute (view_lost_with_held lost)
  | noAnswer asked => exact .noAnswer asked
  | tooBig goes big whole => exact .tooBig goes big whole
  | routeFailed seen next goesOn fails =>
    exact .routeFailed seen next goesOn
      (fails.imp (fun h0 hop hw => h0 hop (view_way_with_held_iff.mp hw))
        (fun ⟨hr, p, hop, b, hw, hout, hne⟩ => ⟨hr, p, hop, b, view_way_with_held hw, hout, hne⟩))
  | rejected refused => exact .rejected refused
  | outOfHops goes last => exact .outOfHops goes last
  | offRoute seen passes strict other => exact .offRoute seen passes strict other
  | wrongOption seen wrong => exact .wrongOption seen wrong

private theorem view_error6_with_held {R : Type} {v : View R} {h1 : List Kept}
    {k : Kept} {t c : Nat} {rest : Octets}
    (h : v.Error6 k t c rest) : ({ v with held := h1 } : View R).Error6 k t c rest := by
  cases h with
  | noRoute lost => exact .noRoute (view_lost_with_held lost)
  | noLink goes small => exact .noLink goes small
  | rejected refused => exact .rejected refused
  | staysOnLink goes link => exact .staysOnLink goes link
  | noAnswer asked => exact .noAnswer asked
  | noSource ns => exact .noSource ns
  | tooBig goes big => exact .tooBig goes big
  | outOfHops goes last => exact .outOfHops goes last

private theorem view_tellsError_with_held {R : Type} {v : View R} {h1 : List Kept}
    {k : Kept} {out : Octets} (h : v.TellsError k out) :
    ({ v with held := h1 } : View R).TellsError k out := by
  obtain ⟨me, t, c, rest, quote, msg, hown, hq, hbody⟩ := h
  refine ⟨me, t, c, rest, quote, msg, hown, hq, ?_⟩
  by_cases hv4 : IsV4 k.octets
  · simp only [hv4, ↓reduceIte] at hbody ⊢
    exact ⟨view_error4_with_held hbody.1, hbody.2⟩
  · simp only [hv4, ↓reduceIte] at hbody ⊢
    exact ⟨view_error6_with_held hbody.1, hbody.2⟩

private theorem view_answersEcho_with_held {R : Type} {v : View R} {h1 : List Kept}
    {k : Kept} {me : Octets} (h : v.AnswersEcho k me) :
    ({ v with held := h1 } : View R).AnswersEcho k me := by
  cases h with
  | itself own => exact .itself own
  | ofMany other many mine came => exact .ofMany other many mine came

private theorem view_replies_with_held {R : Type} {v : View R} {h1 : List Kept}
    {k : Kept} {out : Octets} (h : v.Replies k out) :
    ({ v with held := h1 } : View R).Replies k out :=
  let ⟨me, msg, hans, hlen, hbody⟩ := h
  ⟨me, msg, view_answersEcho_with_held hans, hlen, hbody⟩

private theorem view_question_with_held {R : Type} {v : View R} {h1 : List Kept}
    {p : Nat} {me a f : Octets} (h : v.Question p me a f) :
    ({ v with held := h1 } : View R).Question p me a f := by
  cases h with
  | arp mine four => exact .arp mine four
  | solicit mine usable dest written => exact .solicit mine usable dest written

private theorem view_answer_with_held {R : Type} {v : View R} {h1 : List Kept}
    {p : Nat} {me q f : Octets} (h : v.Answer p me q f) :
    ({ v with held := h1 } : View R).Answer p me q f := by
  cases h with
  | arp mine four six asks => exact .arp mine four six asks
  | advertise mine asks about written => exact .advertise mine asks about written

/-- Every `Step` rule is invariant under permuting `v.held`. -/
theorem step_of_held_perm {R : Type} {rule : Rule R} {v after : View R} {k : Kept}
    {out : List Sent} {new h1 : List Kept}
    (hp : h1.Perm v.held) (hs : Step rule v k out new after) :
    Step rule { v with held := h1 } k out new { after with held := h1 } := by
  cases hs with
  | received hst hsh hans hwr => exact .received hst hsh hans hwr
  | routed hst hsh hgo hway hans hwr => exact .routed hst hsh hgo (view_way_with_held hway) hans hwr
  | notReceived hst hsh hans => exact .notReceived hst hsh hans
  | notRouted hst hsh hgo hway hans => exact .notRouted hst hsh hgo (view_way_with_held hway) hans
  | cantReceive hst hsh hans hunw => exact .cantReceive hst hsh hans hunw
  | cantRoute hst hsh hgo hway hans hunw => exact .cantRoute hst hsh hgo (view_way_with_held hway) hans hunw
  | drops => exact .drops
  | tells hmay herr => exact .tells (view_mayTell_with_held hmay) (view_tellsError_with_held herr)
  | replies hfirst hst hrep => exact .replies hfirst hst (view_replies_with_held hrep)
  | waits hst hlv hbet => exact .waits hst hlv (fun o ho => let ⟨hm, hr⟩ := hbet o ho; ⟨view_mayTell_with_held hm, hr⟩)
  | looks hst hnext hlook => exact .looks hst hnext (view_looks_of_held_perm hp hlook)
  | sends hst hway hat hmtu hpc hfr => exact .sends hst (view_way_with_held hway) hat hmtu hpc hfr
  | hands hst hway => exact .hands hst (view_way_with_held hway)

/-- Every `Move` preserves permutation equivalence of `View.held`. -/
theorem move_of_held_perm {R : Type} {rule : Rule R} {v after : View R} {out : List Sent}
    {h1 : List Kept} (hp : h1.Perm v.held) (hm : Move rule v out after) :
    ∃ h2, h2.Perm after.held ∧ Move rule { v with held := h1 } out { after with held := h2 } := by
  cases hm with
  | reads hnext hat hcar => exact ⟨_, hp.append_right _, .reads hnext hat hcar⟩
  | packet hheld hstep =>
    obtain ⟨b1, o1, hb1, hbo⟩ := perm_split_of_mem (hheld ▸ hp)
    have hm' := Move.packet hb1 (step_of_held_perm hp hstep)
    exact ⟨_, perm_insert_middle hbo, hm'⟩
  | asks hlink hmay hsp hq =>
    cases hmay with
    | first hruns =>
      exact ⟨h1, hp, Move.asks (v := { v with held := h1 }) hlink
        (View.MayAsk.first (v := { v with held := h1 }) hruns) hsp (view_question_with_held hq)⟩
    | again hwanted =>
      exact ⟨h1, hp, Move.asks (v := { v with held := h1 }) hlink
        (View.MayAsk.again (v := { v with held := h1 }) hwanted) hsp (view_question_with_held hq)⟩
  | ends hruns halone =>
    exact ⟨h1, hp, Move.ends (v := { v with held := h1 }) hruns (fun k hk => halone k (hp.subset hk))⟩
  | tests hlink hun htest =>
    exact ⟨h1, hp, Move.tests (v := { v with held := h1 }) hlink hun htest⟩
  | answers hlink how hans =>
    exact ⟨h1, hp, Move.answers (v := { v with held := h1 }) hlink how (view_answer_with_held hans)⟩

/-- `Moves` preserves permutation equivalence of `View.held`. -/
theorem moves_of_held_perm {R : Type} {rule : Rule R} {v after : View R} {sent : List Sent}
    {h1 : List Kept} (hp : h1.Perm v.held) (hm : Moves rule v sent after) :
    ∃ h2, h2.Perm after.held ∧ Moves rule { v with held := h1 } sent { after with held := h2 } := by
  induction hm generalizing h1 with
  | none _ => exact ⟨h1, hp, .none _⟩
  | next m _ ih =>
    obtain ⟨h2, hp2, m'⟩ := move_of_held_perm hp m
    obtain ⟨h3, hp3, r'⟩ := ih hp2
    exact ⟨h3, hp3, .next m' r'⟩

/-- `Moves` up to a permutation of the resulting `held` list. -/
def MovesPerm {R : Type} (rule : Rule R) (v : View R) (sent : List Sent) (after : View R) : Prop :=
  ∃ h', h'.Perm after.held ∧ Moves rule v sent { after with held := h' }

theorem movesPerm_of_moves {R : Type} {rule : Rule R} {v after : View R} {sent : List Sent}
    (hm : Moves rule v sent after) : MovesPerm rule v sent after :=
  ⟨after.held, .refl _, hm⟩

theorem movesPerm_none {R : Type} (rule : Rule R) (v : View R) : MovesPerm rule v [] v :=
  movesPerm_of_moves (.none v)

theorem movesPerm_cons {R : Type} (rule : Rule R) {v mid after : View R} {out more : List Sent}
    (hm : Move rule v out mid) (hr : MovesPerm rule mid more after) :
    MovesPerm rule v (out ++ more) after := by
  obtain ⟨h', hp, hmv⟩ := hr
  exact ⟨h', hp, .next hm hmv⟩

theorem movesPerm_trans {R : Type} (rule : Rule R) {v mid after : View R} {out1 out2 : List Sent}
    (h1 : MovesPerm rule v out1 mid) (h2 : MovesPerm rule mid out2 after) :
    MovesPerm rule v (out1 ++ out2) after := by
  obtain ⟨h1', hp1, hm1⟩ := h1
  obtain ⟨h2', hp2, hm2⟩ := h2
  obtain ⟨h3', hp3, hm2'⟩ := moves_of_held_perm hp1 hm2
  exact ⟨h3', hp3.trans hp2, moves_trans rule hm1 hm2'⟩

private theorem view_begin_of_held_perm {D R : Type} {v : View R} {h1 : List Kept}
    (hp : h1.Perm v.held) (seen : Seen) (call : Call D R) :
    ∃ hb, hb.Perm (v.begin seen call).held ∧
      ({ v with held := h1 } : View R).begin seen call = { v.begin seen call with held := hb } := by
  cases call with
  | setPort p new => exact ⟨_, hp.filter _, rfl⟩
  | setIpAddrs _ _ | setRoutes _ | deviceMut _ _ | release | counts _ | addresses => exact ⟨h1, hp, rfl⟩
  | setRule _ => exact ⟨[], .refl _, rfl⟩
  | poll now =>
    refine ⟨h1, ?_, ?_⟩
    · by_cases h : v.now.micros.val < now.micros.val <;> simp [View.begin, View.at, h, hp]
    · by_cases h : v.now.micros.val < now.micros.val <;> simp [View.begin, View.at, h]
  | receive now =>
    refine ⟨h1, ?_, ?_⟩
    · by_cases h : v.now.micros.val < now.micros.val <;> simp [View.begin, View.at, h, hp]
    · by_cases h : v.now.micros.val < now.micros.val <;> simp [View.begin, View.at, h]
  | transmit now _ =>
    refine ⟨h1, ?_, ?_⟩
    · by_cases h : v.now.micros.val < now.micros.val <;> simp [View.begin, View.at, h, hp]
    · by_cases h : v.now.micros.val < now.micros.val <;> simp [View.begin, View.at, h]
  | send => exact ⟨_, hp.append_right _, rfl⟩

theorem view_inTime_of_held_perm {D R : Type} {v : View R} {h1 : List Kept}
    {seen : Seen} {call : Call D R} (hp : h1.Perm v.held) (ht : v.InTime seen call) :
    ({ v with held := h1 } : View R).InTime seen call := by
  cases call with
  | poll _ => exact ⟨fun k hk => ht.1 k (hp.subset hk), ht.2⟩
  | _ => trivial

/-- `Allows` up to a permutation of the resulting `held` list. -/
def AllowsPerm {D R : Type} (rule : Rule R) (v : View R) (call : Call D R) (seen : Seen)
    (after : View R) : Prop :=
  ∃ h', h'.Perm after.held ∧ Allows rule v call seen { after with held := h' }

theorem allowsPerm_of_allows {D R : Type} {rule : Rule R} {v after : View R}
    {call : Call D R} {seen : Seen} (ha : Allows rule v call seen after) :
    AllowsPerm rule v call seen after :=
  ⟨after.held, .refl _, ha⟩

theorem allowsPerm_of_movesPerm {D R : Type} (rule : Rule R) {v after : View R}
    {call : Call D R} {seen : Seen} {sent : List Sent}
    (htaken : seen.taken = true)
    (hwent : ∀ p, seen.went p = framesBy p sent)
    (hhanded : seen.handed.toList = handedOver sent)
    (hmoves : MovesPerm rule (v.begin seen call) sent after)
    (htime : after.InTime seen call) :
    AllowsPerm rule v call seen after := by
  obtain ⟨h', hp, hmv⟩ := hmoves
  exact ⟨h', hp, allows_of_moves rule htaken hwent hhanded hmv (view_inTime_of_held_perm hp htime)⟩

theorem allows_of_held_perm {D R : Type} {rule : Rule R} {v after : View R}
    {call : Call D R} {seen : Seen} {h1 : List Kept}
    (hp : h1.Perm v.held) (ha : Allows rule v call seen after) :
    ∃ h2, h2.Perm after.held ∧ Allows rule { v with held := h1 } call seen { after with held := h2 } := by
  obtain ⟨sent, hwent, hhanded, hbody⟩ := ha
  cases htk : seen.taken with
  | false =>
    simp only [htk, Bool.false_eq_true, ↓reduceIte] at hbody
    obtain ⟨hsent, rfl⟩ := hbody
    refine ⟨h1, hp, sent, hwent, hhanded, ?_⟩
    simp only [htk, Bool.false_eq_true, ↓reduceIte, hsent, and_self]
  | true =>
    simp only [htk, ↓reduceIte] at hbody
    obtain ⟨hmv, htime⟩ := hbody
    obtain ⟨hb, hpb, hbeg⟩ := view_begin_of_held_perm hp seen call
    obtain ⟨h2, hp2, hmv'⟩ := moves_of_held_perm hpb hmv
    exact ⟨h2, hp2, allows_of_moves rule htk hwent hhanded (hbeg.symm ▸ hmv')
      (view_inTime_of_held_perm hp2 htime)⟩

private theorem allowsAll_of_invariant_perm_aux {D R : Type} (rule : Rule R) (r : Router D R)
    (Inv : r.State → View R → Prop)
    (hstep : ∀ s v call seen s', Inv s v → r.Does s call seen s' →
      ∃ v', AllowsPerm rule v call seen v' ∧ Inv s' v')
    {s last : r.State} {run : List (Call D R × Seen)} {v : View R} {h1 : List Kept}
    (hinv : Inv s v) (hp : h1.Perm v.held) (hruns : Runs r s run last) :
    AllowsAll rule { v with held := h1 } run := by
  induction hruns generalizing v h1 with
  | none _ => exact AllowsAll.none _
  | next hdoes _ ih =>
    obtain ⟨v', ⟨h', hp', hallows⟩, hinv'⟩ := hstep _ v _ _ _ hinv hdoes
    obtain ⟨h2, hp2, hallows'⟩ := allows_of_held_perm hp hallows
    exact AllowsAll.next (by cases v'; exact hallows') (ih hinv' (hp2.trans hp'))

/-- Top-level containment induction principle allowing per-step `held` permutations. -/
theorem contained_of_invariant_perm {D R : Type} (rule : Rule R) (r : Router D R)
    (Inv : r.State → View R → Prop)
    (hinit : ∀ ports routes program made steps,
      r.Made ports routes program (some made) steps → Inv made (View.start ports routes program))
    (hstep : ∀ s v call seen s', Inv s v → r.Does s call seen s' →
      ∃ v', AllowsPerm rule v call seen v' ∧ Inv s' v') :
    Contained rule r := by
  intro ports routes program made last steps run hmade hruns
  exact allowsAll_of_invariant_perm_aux rule r Inv hstep
    (hinit ports routes program made steps hmade) (.refl _) hruns

/-! ## Accessor lemmas for `View.{at, without, set, went, start}` -/

theorem view_at_now_val {R : Type} (v : View R) (now : Instant) :
    (v.at now).now.micros.val = max v.now.micros.val now.micros.val := by
  unfold View.at
  split
  · dsimp only; omega
  · omega

theorem view_at_now_ge_left {R : Type} (v : View R) (now : Instant) :
    v.now.micros.val ≤ (v.at now).now.micros.val := by
  rw [view_at_now_val]; omega

theorem view_at_ports {R : Type} (v : View R) (now : Instant) : (v.at now).ports = v.ports := by
  unfold View.at; split <;> rfl

theorem view_at_routes {R : Type} (v : View R) (now : Instant) : (v.at now).routes = v.routes := by
  unfold View.at; split <;> rfl

theorem view_at_rule {R : Type} (v : View R) (now : Instant) : (v.at now).rule = v.rule := by
  unfold View.at; split <;> rfl

theorem view_at_held {R : Type} (v : View R) (now : Instant) : (v.at now).held = v.held := by
  unfold View.at; split <;> rfl

theorem view_at_lookups {R : Type} (v : View R) (now : Instant) : (v.at now).lookups = v.lookups := by
  unfold View.at; split <;> rfl

theorem view_at_told {R : Type} (v : View R) (now : Instant) : (v.at now).told = v.told := by
  unfold View.at; split <;> rfl

theorem view_at_At {R : Type} (v : View R) (now : Instant) (p : Nat) (set : PortSet) :
    (v.at now).At p set ↔ v.At p set := by
  unfold View.At; rw [view_at_ports]

theorem view_without_ports_length {R : Type} (v : View R) (p : Usize) :
    (v.without p).ports.length = v.ports.length :=
  List.length_set

theorem view_without_lookups {R : Type} (v : View R) (p : Usize) :
    (v.without p).lookups = v.lookups.filter (·.hop.1 ≠ p.val) := rfl

theorem view_set_ports_length {R : Type} (v : View R) (p : Usize) (s : Option PortSet) :
    (v.set p s).ports.length = v.ports.length :=
  List.length_set

theorem view_set_lookups {R : Type} (v : View R) (p : Usize) (s : Option PortSet) :
    (v.set p s).lookups = v.lookups := rfl

theorem view_start_lookups {D R : Type} (ports : List (NewPort D)) (routes : List RouteBy) (program : R) :
    (View.start ports routes program).lookups = [] := rfl

private theorem move_nil_asked_backed {R : Type} {rule : Rule R} {v v' : View R}
    (hm : Move rule v [] v') :
    (∀ p a, (∃ k ∈ v'.held, k.Asked (p, a)) →
      (∃ k ∈ v.held, k.Asked (p, a)) ∨ (∃ lk ∈ v'.lookups, lk.hop = (p, a))) ∧
    (∀ p a, (∃ lk ∈ v.lookups, lk.hop = (p, a)) → (∃ k ∈ v'.held, k.Asked (p, a)) →
      ∃ lk ∈ v'.lookups, lk.hop = (p, a)) := by
  cases hm with
  | reads _ _ _ =>
    refine ⟨fun p a ⟨k, hk, hka⟩ => ?_, fun p a hlk _ => hlk⟩
    simp only [List.mem_append, List.mem_map] at hk
    rcases hk with hm | ⟨_, _, rfl⟩
    · exact Or.inl ⟨k, hm, hka⟩
    · rcases hka with ⟨_, _, _, _, hst, _⟩; cases hst
  | ends hruns halone =>
    refine ⟨fun _ _ hk => Or.inl hk, fun p a ⟨lk, hlk, hhop⟩ ⟨k, hk, hka⟩ => ?_⟩
    rw [hruns] at hlk
    simp only [List.mem_append, List.mem_cons] at hlk
    rcases hlk with hm | rfl | hm
    · exact ⟨lk, List.mem_append_left _ hm, hhop⟩
    · rw [hhop] at halone; exact False.elim (halone k hk hka)
    · exact ⟨lk, List.mem_append_right _ hm, hhop⟩
  | packet hheld hstep =>
    have hnot_asked_of : ∀ {k0 : Kept} {p a}, (∀ s f h g, k0.stage ≠ .waits s f h g true) → ¬ k0.Asked (p, a) :=
      fun hne ⟨s, f, h, g, hst, _⟩ => hne s f h g hst
    have hstep_cases : ∀ {before rest new : List Kept} {k0 : Kept} {after : View R},
        v.held = before ++ k0 :: rest →
        after.lookups = v.lookups →
        (∀ x ∈ new, ∀ p a, x.Asked (p, a) → False) →
        (∀ p a, (∃ x ∈ before ++ new ++ rest, x.Asked (p, a)) →
          (∃ x ∈ v.held, x.Asked (p, a)) ∨ (∃ lk ∈ after.lookups, lk.hop = (p, a))) ∧
        (∀ p a, (∃ lk ∈ v.lookups, lk.hop = (p, a)) → (∃ x ∈ before ++ new ++ rest, x.Asked (p, a)) →
          ∃ lk ∈ after.lookups, lk.hop = (p, a)) := fun hh hlk_eq hno =>
      ⟨fun p a ⟨x, hx, hxa⟩ => by
         simp only [List.mem_append] at hx
         rcases hx with (hm | hm) | hm
         · exact Or.inl ⟨x, by rw [hh]; exact List.mem_append_left _ hm, hxa⟩
         · exact False.elim (hno x hm p a hxa)
         · exact Or.inl ⟨x, by rw [hh]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm), hxa⟩,
       fun _ _ hlk _ => hlk_eq ▸ hlk⟩
    cases hstep with
    | drops | cantReceive _ _ _ _ | cantRoute _ _ _ _ _ _ =>
      exact hstep_cases hheld rfl fun _ hx _ _ _ => nomatch hx
    | received _ _ _ _ | routed _ _ _ _ _ _ | tells _ _ | replies _ _ _ =>
      refine hstep_cases hheld rfl fun x hx p a hxa => ?_
      rw [List.mem_singleton] at hx
      subst hx; exact hnot_asked_of (fun _ _ _ _ h => by cases h) hxa
    | notReceived _ _ _ | notRouted _ _ _ _ _ =>
      refine hstep_cases hheld rfl fun x hx p a hxa => ?_
      simp only [Kept.refused] at hx
      split at hx
      · cases hx
      · rw [List.mem_singleton] at hx
        subst hx; exact hnot_asked_of (fun _ _ _ _ h => by cases h) hxa
    | waits _ _ _ =>
      refine hstep_cases hheld rfl fun x hx p a hxa => ?_
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨_, _, rfl⟩ <;> exact hnot_asked_of (fun _ _ _ _ h => by cases h) hxa
    | @looks _ _ hop _ a0 _ _ hnext hlook =>
      have ha_eq : ∀ p a, (p, a) ∈ neighbor hop → (p, a) = a0 := fun p a hmem => by
        cases hop with
        | Host => cases hnext
        | Port q ip =>
          simp only [neighbor, List.mem_singleton] at hnext hmem
          exact hmem.trans hnext.symm
      cases hlook with
      | joins hmem hhop _ =>
        refine ⟨fun p a ⟨x, hx, hxa⟩ => ?_, fun _ _ hlk _ => hlk⟩
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hm | rfl) | hm
        · exact Or.inl ⟨x, by rw [hheld]; exact List.mem_append_left _ hm, hxa⟩
        · rcases hxa with ⟨_, _, _, _, hst, hm2⟩
          cases hst; rw [ha_eq p a hm2]; exact Or.inr ⟨_, hmem, hhop⟩
        · exact Or.inl ⟨x, by rw [hheld]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm), hxa⟩
      | begins _ _ =>
        refine ⟨fun p a ⟨x, hx, hxa⟩ => ?_,
          fun p a ⟨lk, hlk, hhop⟩ _ => ⟨lk, List.mem_append_left _ hlk, hhop⟩⟩
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hm | rfl) | hm
        · exact Or.inl ⟨x, by rw [hheld]; exact List.mem_append_left _ hm, hxa⟩
        · rcases hxa with ⟨_, _, _, _, hst, hmem⟩
          cases hst; rw [ha_eq p a hmem]
          exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
        · exact Or.inl ⟨x, by rw [hheld]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm), hxa⟩

theorem moves_nil_asked_backed_both {R : Type} {rule : Rule R} {v v' : View R}
    (hmv : Moves rule v [] v') :
    (∀ p a, (∃ k ∈ v'.held, k.Asked (p, a)) →
      (∃ k ∈ v.held, k.Asked (p, a)) ∨ (∃ lk ∈ v'.lookups, lk.hop = (p, a))) ∧
    (∀ p a, (∃ lk ∈ v.lookups, lk.hop = (p, a)) → (∃ k ∈ v'.held, k.Asked (p, a)) →
      ∃ lk ∈ v'.lookups, lk.hop = (p, a)) := by
  generalize hout : ([] : List Sent) = out at hmv
  induction hmv with
  | none _ => exact ⟨fun _ _ h => Or.inl h, fun _ _ h _ => h⟩
  | next hm _ ih =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hout.symm
    obtain ⟨h1, h2⟩ := move_nil_asked_backed hm
    obtain ⟨ih1, ih2⟩ := ih rfl
    refine ⟨fun p a ha => (ih1 p a ha).elim (fun hmid => (h1 p a hmid).elim Or.inl (fun hlk => Or.inr (ih2 p a hlk ha))) Or.inr,
      fun p a hlk ha => (ih1 p a ha).elim (fun hmid => ih2 p a (h2 p a hlk hmid) ha) id⟩

theorem moves_nil_asked_backed {R : Type} {rule : Rule R} {v v' : View R}
    (hmv : Moves rule v [] v') :
    ∀ p a, (∃ k ∈ v'.held, k.Asked (p, a)) →
      (∃ k ∈ v.held, k.Asked (p, a)) ∨ (∃ lk ∈ v'.lookups, lk.hop = (p, a)) :=
  (moves_nil_asked_backed_both hmv).1

theorem movesPerm_nil_asked_backed {R : Type} {rule : Rule R} {v v' : View R}
    (hmv : MovesPerm rule v [] v') :
    ∀ p a, (∃ k ∈ v'.held, k.Asked (p, a)) →
      (∃ k ∈ v.held, k.Asked (p, a)) ∨ (∃ lk ∈ v'.lookups, lk.hop = (p, a)) := by
  obtain ⟨held', hperm, hm⟩ := hmv
  intro p a ⟨k, hk, hka⟩
  exact moves_nil_asked_backed hm p a ⟨k, hperm.symm.subset hk, hka⟩

end RouterProofs.Contained.Top

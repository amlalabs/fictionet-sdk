import TcpLayer.Lemmas.Emit.OfferedEdgeInv

/-! # What was sent and is not acknowledged ends by the highest offered edge

`una_before_edge`: while an octet is outstanding on a log whose events meet `EventOk`, SND.UNA lies
before the highest edge the peer offered. Every octet went before the highest edge of its time
(`OfferedEdgeOk`), that edge never moves left, and an acknowledged segment leaves the queue. A SYN
goes before any edge is offered, so ours must carry no text.

`Held` is the invariant over the log. -/

open TcpProtoSpec
open TcpProtoSpec.SendStream (u32_sub_add_split lt32_iff octetStep_fold)
open TcpLayerTopEmitOfferedEdgeInv

set_option autoImplicit false

namespace TcpLayerTopEmitHeldBeforeEdge

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}

/-- Before the first edge there is no SND.WND and nothing is outstanding; from then on each
outstanding segment ends by the highest edge. -/
structure Held (st : SndState) (best : Option UInt32) (queue : List SentOctet) : Prop where
  unset : best = none → st.wnd = none ∧ queue = []
  ends : ∀ e, best = some e → ∀ h ∈ queue, (h.keepUntil - st.una).toNat ≤ (e - st.una).toNat

/-- A segment that offers no edge leaves SND.WND. -/
theorem wnd_of_no_offer {e : Event} (none : offeredEdge a (p, e) = none) :
    (sndStep a (sndState a p) (p, e)).wnd = (sndState a p).wnd := by
  cases e with
  | sent t => unfold sndStep; cases (sndState a p).iss <;> dsimp only <;> repeat' split
              all_goals rfl
  | received r =>
    rw [offeredEdge_received] at none
    unfold sndStep
    dsimp only
    split at none
    · rename_i takes
      rw [ite_eq_left takes]
      split at none
      · cases none
      · rename_i outside
        simp only [Bool.not_eq_true] at outside
        simp only [outside, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · rename_i passes
      rw [ite_eq_right passes]
      split at none
      · cases none
      · rename_i other
        rw [ite_eq_right other]
  | _ => rfl

/-- A segment sent leaves SND.UNA once ISS is chosen. -/
theorem una_of_sent {t : Tx} (chosen : (sndState a p).iss ≠ none) :
    (sndState a (p ++ [.sent t])).una = (sndState a p).una := by
  rw [ZeroWindow.sndState_append]
  exact (sent_fields a (sndState a p) p t).2.1.resolve_right chosen

/-- Only a segment sent adds to what is outstanding. -/
theorem queue_of_other {e : Event} (other : ∀ t, e ≠ .sent t) :
    ∀ h ∈ sentOctets a (p ++ [e]), h ∈ sentOctets a p := by
  intro h member
  cases e with
  | sent t => exact absurd rfl (other t)
  | received r =>
    rw [SendStream.sentOctets_received] at member
    split at member
    · exact (List.mem_filter.mp member).1
    · exact member
  | _ => rwa [SendStream.sentOctets_other _ _ _ rfl rfl] at member

/-- The later of two edges is no nearer to `u`, when the first lies less than 2^31 past it. -/
theorem laterEdge_far {u e e' : UInt32} {offer : Option UInt32} (near : (e - u).toNat < 2147483648)
    (is : laterEdge (some e) offer = some e') : (e - u).toNat ≤ (e' - u).toNat := by
  cases offer with
  | none => obtain rfl := Option.some.inj is; exact le_rfl
  | some c =>
    simp only [laterEdge, Option.some.injEq] at is
    subst is
    split
    · rename_i later
      have := (lt32_iff e c).mp later
      have := u32_sub_add_split u e c
      omega
    · exact le_rfl

/-- What ends by `e` from `u` ends by it from `v` too, when it lies past both. -/
theorem ends_from {u v k e : UInt32} (ends : (k - u).toNat ≤ (e - u).toNat)
    (near : (e - u).toNat < 1073741824) (low : 1 ≤ (k - v).toNat) (high : (k - v).toNat < 1073741824) :
    (k - v).toNat ≤ (e - v).toNat ∧ (e - v).toNat < 2147483648 := by
  have := toNat_lt (v - u)
  have := toNat_lt (e - v)
  have := u32_sub_add_split u v k
  have := u32_sub_add_split u v e
  omega

/-- The end of the text of a segment, when its last octet is before `e`. -/
theorem end_le_edge {u e first : UInt32} {len : Nat} (some_ : 0 < len)
    (last : lt32 (first + UInt32.ofNat (len - 1)) e = true)
    (after : 1 ≤ ((first + UInt32.ofNat len) - u).toNat)
    (near : ((first + UInt32.ofNat len) - u).toNat < 1073741824) (edge : (e - u).toNat < 1073741824) :
    ((first + UInt32.ofNat len) - u).toNat ≤ (e - u).toNat := by
  have := (lt32_iff _ e).mp last
  have := toNat_lt (e - (first + UInt32.ofNat len))
  have one := SendStream.sub_pos_le first (Nat.sub_le len 1) (by omega)
  have := u32_sub_add_split (first + UInt32.ofNat (len - 1)) (first + UInt32.ofNat len) e
  have := u32_sub_add_split u (first + UInt32.ofNat len) e
  omega

theorem offered_of_rules {t : Tx} (rules : SendRules net cfg a p t) : OfferedEdgeOk a p t.seg := by
  unfold SendRules at rules
  repeat first | exact rules | replace rules := rules.2

/-- `Held` over every log whose events meet `EventOk`, our SYNs without text. -/
theorem held_of_events : ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
    (∀ s ∈ ourSyns p, s.data = []) → Held (sndState a p) (maxOfferedEdge a p) (sentOctets a p) := by
  intro p
  induction p using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ is => nomatch is⟩
  | append_singleton p e ih =>
    intro events bare
    have earlier : ∀ pe ∈ withPrefix p, EventOk net cfg a pe := fun pe inside =>
      events pe (by rw [Progress.withPrefix_append]; exact List.mem_append_left _ inside)
    have now : EventOk net cfg a (p, e) :=
      events _ (by rw [Progress.withPrefix_append]; exact List.mem_append_right _ (List.mem_singleton_self _))
    have held := ih earlier fun s inside => bare s (by
      simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append]
      exact List.mem_append_left _ inside)
    have edges := inv_of_events p earlier
    -- Where the queue ends after the event, from SND.UNA.
    have placed : ∀ h ∈ sentOctets a (p ++ [e]), ∀ e', maxOfferedEdge a (p ++ [e]) = some e' →
        1 ≤ (h.keepUntil - (sndState a (p ++ [e])).una).toNat ∧
          (h.keepUntil - (sndState a (p ++ [e])).una).toNat < 1073741824 := by
      intro h inside e' is
      have chosen : (sndState a (p ++ [e])).iss.isSome = true := by
        cases unset : (sndState a (p ++ [e])).iss with
        | none => rw [(inv_of_events _ events).iss_none unset] at is; cases is
        | some _ => rfl
      have flight := SendStream.sndFlight_le_window_max_of_eventOk events chosen
      obtain ⟨-, -, low, high⟩ := SendStream.sentOctets_held_of_eventOk events chosen h inside
      split_ifs at flight <;> omega
    by_cases sent : ∃ t, e = .sent t
    · obtain ⟨t, rfl⟩ := sent
      have same : maxOfferedEdge a (p ++ [.sent t]) = maxOfferedEdge a p := by
        rw [maxOfferedEdge_append]; exact laterEdge_none _
      have rules := now.sent_rules
      refine ⟨fun unset => ?_, fun e' is h inside => ?_⟩
      · obtain ⟨shut, empty⟩ := held.unset (same.symm.trans unset)
        refine ⟨by rw [ZeroWindow.sndState_append, wnd_of_no_offer rfl]; exact shut, ?_⟩
        rw [SendStream.sentOctets_sent]
        split
        · exact empty
        · rename_i counts
          obtain ⟨live, notProbe⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr counts)
          have text := SendStream.send_rules_data_window rules
          unfold DataWindowOk at text
          rw [ite_eq_right (by rw [notProbe]; nofun)] at text
          have none : t.seg.data.length = 0 := by
            by_contra some_
            have syn := (text live).1 0 (by omega)
            simp only [peerAckWindow, shut, Option.map_none] at syn
            have ours : t.seg ∈ ourSyns (p ++ [.sent t]) := by
              simp [ourSyns, txs, Event.tx?, Segment.isSyn, syn]
            exact some_ (by rw [bare _ ours]; rfl)
          rw [none]; exact empty
      · have was := same.symm.trans is
        have una : (sndState a (p ++ [.sent t])).una = (sndState a p).una :=
          una_of_sent fun unset => by rw [edges.iss_none unset] at was; cases was
        obtain ⟨low, high⟩ := placed h inside e' is
        rw [una] at low high ⊢
        rw [SendStream.sentOctets_sent] at inside
        split at inside
        · exact held.ends e' was h inside
        · rename_i counts
          obtain ⟨live, notProbe⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr counts)
          have before := offered_of_rules rules
          unfold OfferedEdgeOk at before
          rw [ite_eq_right (by rw [notProbe]; nofun), was] at before
          have ends : 0 < t.seg.data.length →
              h.keepUntil = t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length →
              (h.keepUntil - (sndState a p).una).toNat ≤ (e' - (sndState a p).una).toNat := by
            intro some_ kept
            rw [kept] at low high ⊢
            exact end_le_edge some_ ((before live).1 _ (by omega)) low high (edges.some_lt e' was)
          rcases (octetStep_fold t _ _ _).2 h inside with
            ⟨old, member, -, -, kept | ⟨kept, -, i, carries, -⟩⟩ | ⟨i, carries, -, -, kept, -⟩
          · rw [kept]; exact held.ends e' was old member
          · exact ends (by omega) kept
          · exact ends (by omega) kept
    · have kept := queue_of_other (a := a) (p := p) (e := e) fun t is => sent ⟨t, is⟩
      have moved := maxOfferedEdge_append a p e
      cases was : maxOfferedEdge a p with
      | none =>
        obtain ⟨shut, empty⟩ := held.unset was
        have empty' : sentOctets a (p ++ [e]) = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun h inside => by
            have := kept h inside
            rw [empty] at this
            cases this
        refine ⟨fun unset => ⟨?_, empty'⟩, fun _ _ h inside => by rw [empty'] at inside; cases inside⟩
        rw [was] at moved
        rw [ZeroWindow.sndState_append, wnd_of_no_offer (moved.symm.trans unset)]
        exact shut
      | some best =>
        rw [was] at moved
        refine ⟨fun unset => ?_, fun e' is h inside => ?_⟩
        · rw [moved] at unset
          cases offer : offeredEdge a (p, e) <;> rw [offer] at unset <;> cases unset
        · obtain ⟨low, high⟩ := placed h inside e' is
          obtain ⟨same, far⟩ := ends_from (held.ends best was h (kept h inside)) (edges.some_lt best was) low high
          exact same.trans (laterEdge_far far (moved.symm.trans is))

/-- While an octet is outstanding, SND.UNA lies before the highest edge offered. -/
theorem una_before_edge (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (bare : ∀ s ∈ ourSyns p, s.data = []) {y : UInt32} (outstanding : sentBefore a p y = true)
    {e : UInt32} (is : maxOfferedEdge a p = some e) : lt32 (sndState a p).una e = true := by
  obtain ⟨h, inside, -⟩ := List.any_eq_true.mp outstanding
  have edges := inv_of_events p events
  have chosen : (sndState a p).iss.isSome = true := by
    cases unset : (sndState a p).iss with
    | none => rw [edges.iss_none unset] at is; cases is
    | some _ => rfl
  have ends := (held_of_events p events bare).ends e is h inside
  obtain ⟨-, -, low, -⟩ := SendStream.sentOctets_held_of_eventOk events chosen h inside
  simpa using lt32_in_window _ e 0 (edges.some_lt e is) (by omega)

end TcpLayerTopEmitHeldBeforeEdge
